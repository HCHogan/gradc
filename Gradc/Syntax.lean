/-!
# Syntax of GraD

Terms and types share one syntax. `Tm Q n` is a term whose free variables are
among `n` de Bruijn indices, index 0 being the innermost binder; `Q` is the type
of grades.

The constructors follow the Coq artifact's `dqtt.ott` (GraD/src in
sweirich/graded-haskell), which differs from the paper's Section 7 in having a
graded box and in annotating each eliminator with its motive. A motive is
stored as a term: the typing rules require it to be `lam r A B`, whose body `B`
is the eliminator's result type with the scrutinee abstracted.
-/

namespace Gradc

inductive Tm (Q : Type) : Nat → Type where
  /-- A variable. -/
  | var {n : Nat} (i : Fin n) : Tm Q n
  /-- The one sort, `Type : Type`. -/
  | type {n : Nat} : Tm Q n
  | unitTy {n : Nat} : Tm Q n
  | unit {n : Nat} : Tm Q n
  /-- `let unit = a in b @ motive` -/
  | letUnit {n : Nat} (a b motive : Tm Q n) : Tm Q n
  /-- `Π x :^q A. B`, binding `x` in `B` -/
  | pi {n : Nat} (q : Q) (A : Tm Q n) (B : Tm Q (n + 1)) : Tm Q n
  /-- `λ x :^q A. a`, binding `x` in `a` -/
  | lam {n : Nat} (q : Q) (A : Tm Q n) (a : Tm Q (n + 1)) : Tm Q n
  | app {n : Nat} (a b : Tm Q n) : Tm Q n
  /-- The graded box type `□_q A` -/
  | boxTy {n : Nat} (q : Q) (A : Tm Q n) : Tm Q n
  /-- `box_q a` -/
  | box {n : Nat} (q : Q) (a : Tm Q n) : Tm Q n
  /-- `let box x = a in b @ motive`, binding `x` in `b` -/
  | letBox {n : Nat} (a : Tm Q n) (b : Tm Q (n + 1)) (motive : Tm Q n) : Tm Q n
  /-- `A₁ ⊕ A₂` -/
  | sum {n : Nat} (A₁ A₂ : Tm Q n) : Tm Q n
  | inj₁ {n : Nat} (a : Tm Q n) : Tm Q n
  | inj₂ {n : Nat} (a : Tm Q n) : Tm Q n
  /-- `case_q a of b₁; b₂ @ motive`; the branches are functions -/
  | case {n : Nat} (q : Q) (a b₁ b₂ motive : Tm Q n) : Tm Q n
  /-- `Σ x :^q A. B`, binding `x` in `B` -/
  | sigma {n : Nat} (q : Q) (A : Tm Q n) (B : Tm Q (n + 1)) : Tm Q n
  /-- `(a, b)` -/
  | pair {n : Nat} (a b : Tm Q n) : Tm Q n
  /-- `spread a to x in b @ motive`, binding `x` in `b`; `b` is a function of
  the second component -/
  | spread {n : Nat} (a : Tm Q n) (b : Tm Q (n + 1)) (motive : Tm Q n) : Tm Q n
  deriving Repr

end Gradc
