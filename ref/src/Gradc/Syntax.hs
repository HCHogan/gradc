-- | GraD's syntax with de Bruijn indices, as in Gradc/Syntax.lean, over any
-- grades with the operations of Gradc/Grade.lean.
module Gradc.Syntax
  ( Grade (..), Lin (..), Triv (..)
  , Tm (..)
  , Sub, subst, rename, up, scons, inst, wk, under, shift2
  ) where

-- | A preordered semiring with decidable order and binary least upper bounds.
class (Eq q, Show q) => Grade q where
  zero, one :: q
  plus, times :: q -> q -> q
  leq :: q -> q -> Bool
  join :: q -> q -> q

-- | The linearity semiring {0, 1, ω}: 1 + 1 = ω, and ≤ is the reflexive
-- closure of 0 ≤ ω and 1 ≤ ω (Gradc/Grade/Lin.lean).
data Lin = Z | O | W
  deriving (Eq, Show, Enum, Bounded)

instance Grade Lin where
  zero = Z
  one = O
  plus Z q = q
  plus q Z = q
  plus _ _ = W
  times Z _ = Z
  times _ Z = Z
  times O q = q
  times q O = q
  times W W = W
  leq p q = p == q || q == W
  join p q
    | p == q = p
    | otherwise = W

-- | The one-element semiring: every grade constraint holds, so only the
-- dependent typing is tested.
data Triv = Triv
  deriving (Eq, Show)

instance Grade Triv where
  zero = Triv
  one = Triv
  plus _ _ = Triv
  times _ _ = Triv
  leq _ _ = True
  join _ _ = Triv

-- | Terms; a variable is its index, 0 the innermost binder. The constructors
-- and the positions of binders are those of Gradc/Syntax.lean.
data Tm q
  = Var Int
  | Type
  | UnitTy
  | Unit
  | LetUnit (Tm q) (Tm q) (Tm q)        -- ^ let unit = a in b @ motive
  | Pi q (Tm q) (Tm q)              -- ^ binds in the codomain
  | Lam q (Tm q) (Tm q)             -- ^ binds in the body
  | App (Tm q) (Tm q)
  | BoxTy q (Tm q)
  | Box q (Tm q)
  | LetBox (Tm q) (Tm q) (Tm q)         -- ^ let box x = a in b @ motive, binds in b
  | Sum (Tm q) (Tm q)
  | Inj1 (Tm q)
  | Inj2 (Tm q)
  | Case q (Tm q) (Tm q) (Tm q) (Tm q)      -- ^ case_q a of b1; b2 @ motive
  | Sigma q (Tm q) (Tm q)           -- ^ binds in the second component's type
  | Pair (Tm q) (Tm q)
  | Spread (Tm q) (Tm q) (Tm q)         -- ^ spread a in b @ motive, binds in b
  deriving (Eq, Show)

type Sub q = Int -> Tm q

up :: Sub q -> Sub q
up _ 0 = Var 0
up s i = wk (s (i - 1))

subst :: Sub q -> Tm q -> Tm q
subst s = go
  where
    go t = case t of
      Var i -> s i
      Type -> Type
      UnitTy -> UnitTy
      Unit -> Unit
      LetUnit a b m -> LetUnit (go a) (go b) (go m)
      Pi q a b -> Pi q (go a) (subst (up s) b)
      Lam q a b -> Lam q (go a) (subst (up s) b)
      App a b -> App (go a) (go b)
      BoxTy q a -> BoxTy q (go a)
      Box q a -> Box q (go a)
      LetBox a b m -> LetBox (go a) (subst (up s) b) (go m)
      Sum a b -> Sum (go a) (go b)
      Inj1 a -> Inj1 (go a)
      Inj2 a -> Inj2 (go a)
      Case q a b1 b2 m -> Case q (go a) (go b1) (go b2) (go m)
      Sigma q a b -> Sigma q (go a) (subst (up s) b)
      Pair a b -> Pair (go a) (go b)
      Spread a b m -> Spread (go a) (subst (up s) b) (go m)

rename :: (Int -> Int) -> Tm q -> Tm q
rename f = subst (Var . f)

scons :: Tm q -> Sub q -> Sub q
scons t _ 0 = t
scons _ s i = s (i - 1)

-- | @inst b a@ is @b[a]@: instantiate the innermost variable.
inst :: Tm q -> Tm q -> Tm q
inst b a = subst (scons a Var) b

wk :: Tm q -> Tm q
wk = rename (+ 1)

-- | @under t@ is @t · ↑@.
under :: Tm q -> Sub q
under t = scons t (\i -> Var (i + 1))

-- | @↑↑@
shift2 :: Sub q
shift2 i = Var (i + 2)
