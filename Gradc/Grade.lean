import Gradc.Fin

/-!
# Grades

GraD is parameterised by a preordered semiring of grades. The laws are those
of the Coq artifact's `usage_sig.v`: multiplication need not be commutative,
and `≤` is only required to be a preorder compatible with `+` and `*`.

A grade vector `GVec Q n` gives a grade to each of the `n` variables in scope,
index 0 being the innermost.
-/

namespace Gradc

/-- A preordered semiring, possibly non-commutative. -/
class POSemiring (Q : Type) extends Add Q, Mul Q, LE Q where
  zero : Q
  one : Q
  add_assoc : ∀ a b c : Q, a + b + c = a + (b + c)
  add_comm : ∀ a b : Q, a + b = b + a
  zero_add : ∀ a : Q, zero + a = a
  mul_assoc : ∀ a b c : Q, a * b * c = a * (b * c)
  one_mul : ∀ a : Q, one * a = a
  mul_one : ∀ a : Q, a * one = a
  zero_mul : ∀ a : Q, zero * a = zero
  mul_zero : ∀ a : Q, a * zero = zero
  add_mul : ∀ a b c : Q, (a + b) * c = a * c + b * c
  mul_add : ∀ a b c : Q, a * (b + c) = a * b + a * c
  le_refl : ∀ a : Q, a ≤ a
  le_trans : ∀ a b c : Q, a ≤ b → b ≤ c → a ≤ c
  add_le_add_right : ∀ a b c : Q, a ≤ b → a + c ≤ b + c
  mul_le_mul_right : ∀ a b c : Q, a ≤ b → a * c ≤ b * c
  mul_le_mul_left : ∀ a b c : Q, a ≤ b → c * a ≤ c * b

namespace POSemiring

variable {Q : Type} [POSemiring Q]

instance : OfNat Q 0 := ⟨zero⟩
instance : OfNat Q 1 := ⟨one⟩

@[simp] theorem zero_add' (a : Q) : 0 + a = a := zero_add a
@[simp] theorem add_zero' (a : Q) : a + 0 = a := by rw [add_comm]; exact zero_add a
@[simp] theorem zero_mul' (a : Q) : 0 * a = 0 := zero_mul a
@[simp] theorem mul_zero' (a : Q) : a * 0 = 0 := mul_zero a
@[simp] theorem one_mul' (a : Q) : 1 * a = a := one_mul a
@[simp] theorem mul_one' (a : Q) : a * 1 = a := mul_one a

theorem add_le_add {a b c d : Q} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d :=
  le_trans _ _ _ (add_le_add_right _ _ _ h₁)
    (by rw [add_comm b c, add_comm b d]; exact add_le_add_right _ _ _ h₂)

end POSemiring

/-- A grade for each of `n` variables; index 0 is the innermost. -/
def GVec (Q : Type) (n : Nat) : Type := Fin n → Q

namespace GVec

open POSemiring

section
variable {Q : Type} {n : Nat}

/-- The vector of the empty scope. -/
def nil : GVec Q 0 := Fin.elim0

/-- Extend a vector with the grade of a new innermost variable. -/
def cons (q : Q) (γ : GVec Q n) : GVec Q (n + 1) := scons q γ

@[ext] theorem ext {γ δ : GVec Q n} (h : ∀ i, γ i = δ i) : γ = δ := funext h

@[simp] theorem cons_zero (q : Q) (γ : GVec Q n) : cons q γ 0 = q := rfl
@[simp] theorem cons_succ (q : Q) (γ : GVec Q n) (i : Fin n) : cons q γ i.succ = γ i := rfl

theorem cons_eta (γ : GVec Q (n + 1)) : cons (γ 0) (fun i => γ i.succ) = γ := scons_eta γ

theorem cases {P : GVec Q (n + 1) → Prop} (h : ∀ q γ, P (cons q γ)) (γ : GVec Q (n + 1)) :
    P γ := cons_eta γ ▸ h _ _

end

variable {Q : Type} [POSemiring Q] {n : Nat}

def zero : GVec Q n := fun _ => 0

instance : Add (GVec Q n) := ⟨fun γ δ i => γ i + δ i⟩

/-- Scale every grade on the left: `q · γ`. -/
instance : HMul Q (GVec Q n) (GVec Q n) := ⟨fun q γ i => q * γ i⟩

instance : LE (GVec Q n) := ⟨fun γ δ => ∀ i, γ i ≤ δ i⟩

@[simp] theorem add_apply (γ δ : GVec Q n) (i : Fin n) : (γ + δ) i = γ i + δ i := rfl
@[simp] theorem smul_apply (q : Q) (γ : GVec Q n) (i : Fin n) : (q * γ) i = q * γ i := rfl
@[simp] theorem zero_apply (i : Fin n) : (zero : GVec Q n) i = 0 := rfl

@[simp] theorem cons_add_cons (q r : Q) (γ δ : GVec Q n) :
    cons q γ + cons r δ = cons (q + r) (γ + δ) := by
  ext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

@[simp] theorem smul_cons (p q : Q) (γ : GVec Q n) :
    p * cons q γ = cons (p * q) (p * γ) := by
  ext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

@[simp] theorem cons_le_cons {q r : Q} {γ δ : GVec Q n} :
    cons q γ ≤ cons r δ ↔ q ≤ r ∧ γ ≤ δ := by
  constructor
  · intro h; exact ⟨h 0, fun i => h i.succ⟩
  · intro ⟨hq, hγ⟩ i
    match i with
    | ⟨0, _⟩ => exact hq
    | ⟨k + 1, hk⟩ => exact hγ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem add_comm (γ δ : GVec Q n) : γ + δ = δ + γ := by
  ext i; exact POSemiring.add_comm _ _

theorem add_assoc (γ δ ε : GVec Q n) : γ + δ + ε = γ + (δ + ε) := by
  ext i; exact POSemiring.add_assoc _ _ _

@[simp] theorem zero_add (γ : GVec Q n) : zero + γ = γ := by ext i; simp
@[simp] theorem add_zero (γ : GVec Q n) : γ + zero = γ := by ext i; simp
@[simp] theorem smul_zero (q : Q) : q * (zero : GVec Q n) = zero := by ext i; simp
@[simp] theorem zero_smul (γ : GVec Q n) : (0 : Q) * γ = zero := by ext i; simp
@[simp] theorem one_smul (γ : GVec Q n) : (1 : Q) * γ = γ := by ext i; simp

theorem smul_add (q : Q) (γ δ : GVec Q n) : q * (γ + δ) = q * γ + q * δ := by
  ext i; exact POSemiring.mul_add _ _ _

theorem add_smul (p q : Q) (γ : GVec Q n) : (p + q) * γ = p * γ + q * γ := by
  ext i; exact POSemiring.add_mul _ _ _

theorem mul_smul (p q : Q) (γ : GVec Q n) : (p * q) * γ = p * (q * γ) := by
  ext i; exact POSemiring.mul_assoc _ _ _

theorem le_refl (γ : GVec Q n) : γ ≤ γ := fun _ => POSemiring.le_refl _

theorem le_trans {γ δ ε : GVec Q n} (h₁ : γ ≤ δ) (h₂ : δ ≤ ε) : γ ≤ ε :=
  fun i => POSemiring.le_trans _ _ _ (h₁ i) (h₂ i)

theorem add_le_add {γ γ' δ δ' : GVec Q n} (h₁ : γ ≤ γ') (h₂ : δ ≤ δ') : γ + δ ≤ γ' + δ' :=
  fun i => POSemiring.add_le_add (h₁ i) (h₂ i)

theorem smul_le_smul (q : Q) {γ δ : GVec Q n} (h : γ ≤ δ) : q * γ ≤ q * δ :=
  fun i => POSemiring.mul_le_mul_left _ _ _ (h i)

end GVec

end Gradc
