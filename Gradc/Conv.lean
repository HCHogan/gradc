import Gradc.Step

/-!
# Conversion

Stage 1 is parameterised by the conversion relation used in T-conv, and its
theorems assume `ConvLaws`: the laws the Coq artifact takes as axioms in
`beta.v`. Stage 2 discharges them for β-conversion.

`Consistent` is the artifact's relation with one addition, a case for pairs.
The artifact has none, yet counts a pair as a value, so its axiom
`Beta_consistent` applied to `Beta_refl` of a closed pair is false.
-/

namespace Gradc

variable {Q : Type}

/-- A conversion relation: one relation on the terms of each scope. -/
abbrev Conv (Q : Type) : Type := ∀ {n : Nat}, Tm Q n → Tm Q n → Prop

/-- Two values with the same head form. -/
inductive Consistent : {n : Nat} → Tm Q n → Tm Q n → Prop where
  | type {n : Nat} : Consistent (n := n) .type .type
  | unitTy {n : Nat} : Consistent (n := n) .unitTy .unitTy
  | pi {n : Nat} {q q' : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} :
      Consistent (.pi q A B) (.pi q' A' B')
  | sigma {n : Nat} {q q' : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} :
      Consistent (.sigma q A B) (.sigma q' A' B')
  | boxTy {n : Nat} {q : Q} {A A' : Tm Q n} : Consistent (.boxTy q A) (.boxTy q A')
  | sum {n : Nat} {A₁ A₂ A₁' A₂' : Tm Q n} : Consistent (.sum A₁ A₂) (.sum A₁' A₂')
  | unit {n : Nat} : Consistent (n := n) .unit .unit
  | lam {n : Nat} {q : Q} {A A' : Tm Q n} {a a' : Tm Q (n + 1)} :
      Consistent (.lam q A a) (.lam q A' a')
  | box {n : Nat} {q q' : Q} {a a' : Tm Q n} : Consistent (.box q a) (.box q' a')
  | inj₁ {n : Nat} {a a' : Tm Q n} : Consistent (.inj₁ a) (.inj₁ a')
  | inj₂ {n : Nat} {a a' : Tm Q n} : Consistent (.inj₂ a) (.inj₂ a')
  | pair {n : Nat} {a b a' b' : Tm Q n} : Consistent (.pair a b) (.pair a' b')

/-- The laws stage 1 assumes of its conversion relation. -/
structure ConvLaws (R : Conv Q) : Prop where
  refl : ∀ {n : Nat} (A : Tm Q n), R A A
  symm : ∀ {n : Nat} {A B : Tm Q n}, R A B → R B A
  trans : ∀ {n : Nat} {A B C : Tm Q n}, R A B → R B C → R A C
  step : ∀ {n : Nat} {a a' : Tm Q n}, Step a a' → R a a'
  subst : ∀ {m n : Nat} {A B : Tm Q m} (σ : Subst Q m n), R A B → R (A.subst σ) (B.subst σ)
  subst_arg : ∀ {m n : Nat} (A : Tm Q m) {σ τ : Subst Q m n},
      (∀ i, R (σ i) (τ i)) → R (A.subst σ) (A.subst τ)
  pi_inj : ∀ {n : Nat} {q q' : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)},
      R (.pi q A B) (.pi q' A' B') → q = q' ∧ R A A' ∧ R B B'
  sigma_inj : ∀ {n : Nat} {q q' : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)},
      R (.sigma q A B) (.sigma q' A' B') → q = q' ∧ R A A' ∧ R B B'
  boxTy_inj : ∀ {n : Nat} {q q' : Q} {A A' : Tm Q n},
      R (.boxTy q A) (.boxTy q' A') → q = q' ∧ R A A'
  sum_inj : ∀ {n : Nat} {A₁ A₂ A₁' A₂' : Tm Q n},
      R (.sum A₁ A₂) (.sum A₁' A₂') → R A₁ A₁' ∧ R A₂ A₂'
  consistent : ∀ {n : Nat} {A B : Tm Q n}, R A B → Value A → Value B → Consistent A B

end Gradc
