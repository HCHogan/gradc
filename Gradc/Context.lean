import Gradc.Subst

/-!
# Typing contexts

A context is a telescope: the type of each variable is a term over the
variables before it. The graded half of GraD's contexts is a `GVec` over the
same scope, kept apart, so the two always have the same variables.
-/

namespace Gradc

inductive Ctx (Q : Type) : Nat → Type where
  | nil : Ctx Q 0
  /-- `Δ ▹ A`: a new innermost variable of type `A`. -/
  | snoc {n : Nat} (Δ : Ctx Q n) (A : Tm Q n) : Ctx Q (n + 1)

namespace Ctx

variable {Q : Type}

/-- The type of variable `i`, shifted into the whole context's scope. -/
def get : {n : Nat} → Ctx Q n → Fin n → Tm Q n
  | _, snoc _ A, ⟨0, _⟩ => A.wk
  | _, snoc Δ _, ⟨i + 1, h⟩ => (Δ.get ⟨i, Nat.lt_of_succ_lt_succ h⟩).wk

end Ctx

end Gradc
