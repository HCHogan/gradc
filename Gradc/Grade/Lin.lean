import Gradc.Grade

/-!
# The linearity semiring `{0, 1, ω}`

The instance GHC's linear types use, as in Section 3 of the GraD paper:
`1 + 1 = ω`, and the order is the reflexive closure of `0 ≤ ω`, `1 ≤ ω`.
It does not have `0 ≤ 1`, so a linear variable cannot be dropped.
-/

namespace Gradc

inductive Lin where
  | zero
  | one
  | omega
  deriving DecidableEq, Repr

namespace Lin

def add : Lin → Lin → Lin
  | zero, q => q
  | q, zero => q
  | _, _ => omega

def mul : Lin → Lin → Lin
  | zero, _ => zero
  | _, zero => zero
  | one, q => q
  | q, one => q
  | omega, omega => omega

def le (p q : Lin) : Prop := p = q ∨ q = omega

instance (p q : Lin) : Decidable (le p q) := inferInstanceAs (Decidable (_ ∨ _))

instance : POSemiring Lin where
  add := add
  mul := mul
  le := le
  zero := zero
  one := one
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  add_comm a b := by cases a <;> cases b <;> decide
  zero_add a := by cases a <;> decide
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  one_mul a := by cases a <;> decide
  mul_one a := by cases a <;> decide
  zero_mul a := by cases a <;> decide
  mul_zero a := by cases a <;> decide
  add_mul a b c := by cases a <;> cases b <;> cases c <;> decide
  mul_add a b c := by cases a <;> cases b <;> cases c <;> decide
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  add_le_add_right a b c := by cases a <;> cases b <;> cases c <;> decide
  mul_le_mul_right a b c := by cases a <;> cases b <;> cases c <;> decide
  mul_le_mul_left a b c := by cases a <;> cases b <;> cases c <;> decide

/-- A linear variable cannot be discarded. -/
example : ¬ le zero one := by decide

end Lin

end Gradc
