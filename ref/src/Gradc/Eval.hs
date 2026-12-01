-- | Reduction, as in Gradc/Step.lean, and β-conversion decided by comparing
-- normal forms under a bound on the number of steps (Type : Type need not
-- terminate).
module Gradc.Eval
  ( step, isValue, nf, conv, Fuel (..)
  ) where

import Gradc.Syntax

-- | The call-by-name step of Gradc/Step.lean; it is deterministic.
step :: Tm q -> Maybe (Tm q)
step t = case t of
  App (Lam _ _ a) b -> Just (inst a b)
  App a b -> (`App` b) <$> step a
  LetUnit Unit b _ -> Just b
  LetUnit a b m -> (\a' -> LetUnit a' b m) <$> step a
  LetBox (Box _ a) b _ -> Just (inst b a)
  LetBox a b m -> (\a' -> LetBox a' b m) <$> step a
  Case _ (Inj1 a) b1 _ _ -> Just (App b1 a)
  Case _ (Inj2 a) _ b2 _ -> Just (App b2 a)
  Case q a b1 b2 m -> (\a' -> Case q a' b1 b2 m) <$> step a
  Spread (Pair a0 a1) b _ -> Just (App (inst b a0) a1)
  Spread a b m -> (\a' -> Spread a' b m) <$> step a
  _ -> Nothing

-- | Value in Gradc/Step.lean.
isValue :: Tm q -> Bool
isValue t = case t of
  Type -> True
  UnitTy -> True
  Pi {} -> True
  Sigma {} -> True
  BoxTy {} -> True
  Sum {} -> True
  Unit -> True
  Lam {} -> True
  Box {} -> True
  Inj1 _ -> True
  Inj2 _ -> True
  Pair _ _ -> True
  _ -> False

data Fuel = OutOfFuel
  deriving (Eq, Show)

-- | A counter of reduction steps left.
newtype M a = M {runM :: Int -> Either Fuel (a, Int)}

instance Functor M where
  fmap f (M g) = M $ \n -> fmap (\(a, n') -> (f a, n')) (g n)

instance Applicative M where
  pure a = M $ \n -> Right (a, n)
  M f <*> M g = M $ \n -> case f n of
    Left e -> Left e
    Right (h, n') -> fmap (\(a, n'') -> (h a, n'')) (g n')

instance Monad M where
  M g >>= k = M $ \n -> case g n of
    Left e -> Left e
    Right (a, n') -> runM (k a) n'

tick :: M ()
tick = M $ \n -> if n <= 0 then Left OutOfFuel else Right ((), n - 1)

-- | Contract a redex at the head, if there is one.
contract :: Tm q -> Maybe (Tm q)
contract t = case t of
  App (Lam _ _ a) b -> Just (inst a b)
  LetUnit Unit b _ -> Just b
  LetBox (Box _ a) b _ -> Just (inst b a)
  Case _ (Inj1 a) b1 _ _ -> Just (App b1 a)
  Case _ (Inj2 a) _ b2 _ -> Just (App b2 a)
  Spread (Pair a0 a1) b _ -> Just (App (inst b a0) a1)
  _ -> Nothing

-- | Full normal form, normal order.
norm :: Tm q -> M (Tm q)
norm t = do
  t' <- whnf t
  case t' of
    Var i -> pure (Var i)
    Type -> pure Type
    UnitTy -> pure UnitTy
    Unit -> pure Unit
    LetUnit a b m -> LetUnit <$> norm a <*> norm b <*> norm m
    Pi q a b -> Pi q <$> norm a <*> norm b
    Lam q a b -> Lam q <$> norm a <*> norm b
    App a b -> App <$> norm a <*> norm b
    BoxTy q a -> BoxTy q <$> norm a
    Box q a -> Box q <$> norm a
    LetBox a b m -> LetBox <$> norm a <*> norm b <*> norm m
    Sum a b -> Sum <$> norm a <*> norm b
    Inj1 a -> Inj1 <$> norm a
    Inj2 a -> Inj2 <$> norm a
    Case q a b1 b2 m -> Case q <$> norm a <*> norm b1 <*> norm b2 <*> norm m
    Sigma q a b -> Sigma q <$> norm a <*> norm b
    Pair a b -> Pair <$> norm a <*> norm b
    Spread a b m -> Spread <$> norm a <*> norm b <*> norm m

-- | Weak head normal form: reduce the head and the scrutinees.
whnf :: Tm q -> M (Tm q)
whnf t = case t of
  App a b -> again (App <$> whnf a <*> pure b)
  LetUnit a b m -> again ((\a' -> LetUnit a' b m) <$> whnf a)
  LetBox a b m -> again ((\a' -> LetBox a' b m) <$> whnf a)
  Case q a b1 b2 m -> again ((\a' -> Case q a' b1 b2 m) <$> whnf a)
  Spread a b m -> again ((\a' -> Spread a' b m) <$> whnf a)
  _ -> pure t
  where
    again mt = do
      t' <- mt
      case contract t' of
        Just r -> tick >> whnf r
        Nothing -> pure t'

fuel :: Int
fuel = 20000

nf :: Tm q -> Either Fuel (Tm q)
nf t = fst <$> runM (norm t) fuel

-- | β-conversion: equal normal forms.
conv :: Eq q => Tm q -> Tm q -> Either Fuel Bool
conv a b = (==) <$> nf a <*> nf b
