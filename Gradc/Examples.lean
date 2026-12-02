import Gradc.Typing
import Gradc.Beta
import Gradc.Grade.Lin

/-!
# Example derivations

Smoke tests that the rules can be used as intended: one with syntactic
equality for conversion, one that uses T-conv with β-conversion.
-/

namespace Gradc

open Tm

/-- Conversion as syntactic equality. -/
abbrev SynEq : Conv Lin := fun a b => a = b

/-- The polymorphic identity, `λ^0 X:★. λ^1 x:X. x : Π^0 X:★. Π^1 x:X. X`: the
type argument is irrelevant and the term argument is used once. -/
example :
    Typing SynEq .nil .nil
      (lam .zero type (lam .one (var 0) (var 0)))
      (pi .zero type (pi .one (var 0) (var 1))) := by
  -- X:★ ⊢ X : ★
  have hX : Typing SynEq (.snoc .nil type) (.cons 1 ((0 : Lin) * (GVec.nil : GVec Lin 0))) (var 0) type :=
    .var .type
  -- X:★ ⊢ λ^1 x:X. x : Π^1 x:X. X, which uses X zero times
  have h := Typing.lam (Typing.var hX) hX
  have h0 : (0 : Lin) * GVec.cons (1 : Lin) ((0 : Lin) * (GVec.nil : GVec Lin 0)) = .cons 0 .nil := by
    ext i; match i with | ⟨0, _⟩ => rfl
  rw [h0] at h
  exact .lam h .type

/-- T-conv with β-conversion: `unit : (λ^1 X:★. X) Unit`. -/
example :
    Typing (@Beta Lin) .nil .nil unit (app (lam .one type (var 0)) unitTy) := by
  -- X:★ ⊢ X : ★
  have hX : Typing (@Beta Lin) (.snoc .nil type)
      (.cons 1 ((0 : Lin) * (GVec.nil : GVec Lin 0))) (var 0) type :=
    .var .type
  exact .conv .unit (.app (.lam hX .type) .unitTy) (.symm .beta)

end Gradc
