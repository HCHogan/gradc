-- | A bidirectional checker for the rules of docs/design.md, with the
-- linearity semiring and β-conversion.
--
-- It computes the least usage vector a term can be given: a variable uses
-- itself once; T-sub lets any larger vector be given instead, so where a
-- rule fixes a grade (a λ's binder, a motive's, the q of let box and spread)
-- the least usage has to be below it. Where two premises share a vector
-- (case's branches) it is their least upper bound. Premises that type a type
-- are checked and their usage dropped, as in the rules.
--
-- It is sound for the rules, not complete: @inj@ and pairs are only checked
-- against a type, never inferred.
module Gradc.Check
  ( Ctx, Usage, Err (..)
  , infer, check, checkType, wfCtx, lookupTy
  , leqU, plusU, scaleU
  , letBoxBodyTy, caseBranchTy, spreadBodyTy
  ) where

import Control.Monad (unless)
import Gradc.Eval
import Gradc.Syntax

-- | Types of the variables, innermost first, each over the variables after it.
type Ctx q = [Tm q]

-- | A grade for each variable, innermost first.
type Usage q = [q]

-- | Why a term was not accepted: it is ill-typed, or it is outside what the
-- checker can infer (an @inj@ or a pair where a type must be inferred), or
-- conversion ran out of steps.
data Err = Ill String | Incomplete String | Fuel
  deriving (Eq, Show)

plusU :: Grade q => Usage q -> Usage q -> Usage q
plusU = zipWith plus

scaleU :: Grade q => q -> Usage q -> Usage q
scaleU q = map (times q)

joinU :: Grade q => Usage q -> Usage q -> Usage q
joinU = zipWith join

leqU :: Grade q => Usage q -> Usage q -> Bool
leqU u v = and (zipWith leq u v)

zeros :: Grade q => Ctx q -> Usage q
zeros ctx = map (const zero) ctx

lookupTy :: Ctx q -> Int -> Tm q
lookupTy ctx i = rename (+ (i + 1)) (ctx !! i)

ill :: String -> Either Err a
ill = Left . Ill

orFuel :: Either Fuel a -> Either Err a
orFuel = either (const (Left Fuel)) Right

whnfTy :: Tm q -> Either Err (Tm q)
whnfTy = orFuel . nf

convOrFail :: (Eq q, Show q) => String -> Tm q -> Tm q -> Either Err ()
convOrFail what a b = do
  ok <- orFuel (conv a b)
  unless ok (ill (what ++ ": " ++ show a ++ " /= " ++ show b))

-- | The grade of the innermost variable must be at most the binder's.
bound :: Grade q => String -> q -> Usage q -> Either Err (Usage q)
bound what q (u : us)
  | leq u q = Right us
  | otherwise = ill (what ++ ": usage " ++ show u ++ " exceeds " ++ show q)
bound what _ [] = ill (what ++ ": empty usage")

-- | The type of let box's body: @B[(box_q #0) · ↑]@.
letBoxBodyTy :: q -> Tm q -> Tm q
letBoxBodyTy q bt = subst (under (Box q (Var 0))) bt

-- | The type of a case branch, for @inj = Inj1@ or @Inj2@: @Π^q A. B[(inj #0) · ↑]@.
caseBranchTy :: q -> Tm q -> (Tm q -> Tm q) -> Tm q -> Tm q
caseBranchTy q a inj bt = Pi q a (subst (under (inj (Var 0))) bt)

-- | The type of spread's body: @Π^1 A₂. B[(#1, #0) · ↑↑]@.
spreadBodyTy :: Grade q => Tm q -> Tm q -> Tm q
spreadBodyTy a2 bt = Pi one a2 (subst (scons (Pair (Var 1) (Var 0)) shift2) bt)

checkType :: Grade q => Ctx q -> Tm q -> Either Err (Usage q)
checkType ctx t = check ctx t Type

-- | A motive @λ^r A. B@: @A@ is a type, @B@ is a type over it using the
-- bound variable at most @r@.
motive :: Grade q => Ctx q -> q -> Tm q -> Tm q -> Either Err ()
motive ctx r dom b = do
  _ <- checkType ctx dom
  ub <- checkType (dom : ctx) b
  _ <- bound "motive" r ub
  pure ()

-- | Every type in the context is a type over the ones before it.
wfCtx :: Grade q => Ctx q -> Either Err ()
wfCtx [] = pure ()
wfCtx (a : ctx) = wfCtx ctx >> checkType ctx a >> pure ()

infer :: Grade q => Ctx q -> Tm q -> Either Err (Usage q, Tm q)
infer ctx t = case t of
  Var i
    | i >= 0 && i < length ctx ->
        pure ([if j == i then one else zero | j <- [0 .. length ctx - 1]], lookupTy ctx i)
    | otherwise -> ill ("unbound variable " ++ show i)
  Type -> pure (zeros ctx, Type)
  UnitTy -> pure (zeros ctx, Type)
  Unit -> pure (zeros ctx, UnitTy)
  Pi _ a b -> binderTy a b
  Sigma _ a b -> binderTy a b
  Sum a1 a2 -> do
    u1 <- checkType ctx a1
    u2 <- checkType ctx a2
    pure (plusU u1 u2, Type)
  BoxTy _ a -> do
    u <- checkType ctx a
    pure (u, Type)
  Lam q a body -> do
    _ <- checkType ctx a
    (ub, bt) <- infer (a : ctx) body
    u <- bound "lam" q ub
    pure (u, Pi q a bt)
  App f x -> do
    (u1, ft) <- infer ctx f
    ft' <- whnfTy ft
    case ft' of
      Pi q a b -> do
        u2 <- check ctx x a
        pure (plusU u1 (scaleU q u2), inst b x)
      _ -> ill ("applying a non-function of type " ++ show ft')
  Box q a -> do
    (u, at) <- infer ctx a
    pure (scaleU q u, BoxTy q at)
  LetUnit a b (Lam r UnitTy bt) -> do
    motive ctx r UnitTy bt
    u1 <- check ctx a UnitTy
    u2 <- check ctx b (inst bt Unit)
    pure (plusU u1 u2, inst bt a)
  LetBox a b (Lam r (BoxTy q at) bt) -> do
    motive ctx r (BoxTy q at) bt
    u1 <- check ctx a (BoxTy q at)
    ub <- check (at : ctx) b (letBoxBodyTy q bt)
    u2 <- bound "let box" q ub
    pure (plusU u1 u2, inst bt a)
  Case q a b1 b2 (Lam r (Sum a1 a2) bt) -> do
    unless (leq one q) (ill "case: grade below 1")
    motive ctx r (Sum a1 a2) bt
    u1 <- check ctx a (Sum a1 a2)
    u2 <- check ctx b1 (caseBranchTy q a1 Inj1 bt)
    u2' <- check ctx b2 (caseBranchTy q a2 Inj2 bt)
    pure (plusU (scaleU q u1) (joinU u2 u2'), inst bt a)
  Spread a b (Lam r (Sigma q a1 a2) bt) -> do
    motive ctx r (Sigma q a1 a2) bt
    u1 <- check ctx a (Sigma q a1 a2)
    ub <- check (a1 : ctx) b (spreadBodyTy a2 bt)
    u2 <- bound "spread" q ub
    pure (plusU u1 u2, inst bt a)
  LetUnit {} -> ill "let unit: motive is not λ^r Unit. B"
  LetBox {} -> ill "let box: motive is not λ^r (□_q A). B"
  Case {} -> ill "case: motive is not λ^r (A₁ ⊕ A₂). B"
  Spread {} -> ill "spread: motive is not λ^r (Σ^q A₁. A₂). B"
  Inj1 _ -> Left (Incomplete "inj₁ is checked, not inferred")
  Inj2 _ -> Left (Incomplete "inj₂ is checked, not inferred")
  Pair _ _ -> Left (Incomplete "a pair is checked, not inferred")
  where
    binderTy a b = do
      u1 <- checkType ctx a
      ub <- checkType (a : ctx) b
      pure (plusU u1 (drop 1 ub), Type)

-- | Check against a type, which the caller has checked is a type.
check :: Grade q => Ctx q -> Tm q -> Tm q -> Either Err (Usage q)
check ctx t ty = case t of
  Inj1 a -> do
    ty' <- whnfTy ty
    case ty' of
      Sum a1 a2 -> check ctx a a1 <* checkType ctx a2
      _ -> ill ("inj₁ against " ++ show ty')
  Inj2 a -> do
    ty' <- whnfTy ty
    case ty' of
      Sum a1 a2 -> check ctx a a2 <* checkType ctx a1
      _ -> ill ("inj₂ against " ++ show ty')
  Pair a b -> do
    ty' <- whnfTy ty
    case ty' of
      Sigma q at bt -> do
        u1 <- check ctx a at
        u2 <- check ctx b (inst bt a)
        _ <- checkType (at : ctx) bt
        pure (plusU (scaleU q u1) u2)
      _ -> ill ("a pair against " ++ show ty')
  Lam q a body -> do
    ty' <- whnfTy ty
    case ty' of
      Pi q' a' bt | q == q' -> do
        convOrFail "lam's domain" a a'
        _ <- checkType ctx a
        ub <- check (a : ctx) body bt
        bound "lam" q ub
      _ -> viaInfer
  Box q a -> do
    ty' <- whnfTy ty
    case ty' of
      BoxTy q' at | q == q' -> scaleU q <$> check ctx a at
      _ -> viaInfer
  _ -> viaInfer
  where
    viaInfer = do
      (u, ty') <- infer ctx t
      convOrFail "type mismatch" ty' ty
      pure u

