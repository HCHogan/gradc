import Gradc.Typing

/-!
# Lemmas for the metatheory

Grade-vector algebra, the substitution laws the typing rules' motives need,
and inversion of renaming on term formers.
-/

namespace Gradc

namespace GVec

variable {Q : Type} {n : Nat}

/-- Drop the innermost variable's grade. -/
def tail (γ : GVec Q (n + 1)) : GVec Q n := fun i => γ i.succ

@[simp] theorem tail_cons (q : Q) (γ : GVec Q n) : tail (cons q γ) = γ := rfl

theorem cons_head_tail (γ : GVec Q (n + 1)) : cons (γ 0) (tail γ) = γ := cons_eta γ

variable [POSemiring Q]

@[simp] theorem tail_add (γ δ : GVec Q (n + 1)) : tail (γ + δ) = tail γ + tail δ := rfl
@[simp] theorem tail_smul (q : Q) (γ : GVec Q (n + 1)) : tail (q * γ) = q * tail γ := rfl
@[simp] theorem add_head (γ δ : GVec Q (n + 1)) : (γ + δ) 0 = γ 0 + δ 0 := rfl
@[simp] theorem smul_head (q : Q) (γ : GVec Q (n + 1)) : (q * γ) 0 = q * γ 0 := rfl

@[simp] theorem cons_zero_zero : cons (0 : Q) (zero : GVec Q n) = zero := by
  ext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

theorem tail_le {γ δ : GVec Q (n + 1)} (h : γ ≤ δ) : tail γ ≤ tail δ := fun i => h i.succ

theorem add_left_comm (γ δ ε : GVec Q n) : γ + (δ + ε) = δ + (γ + ε) := by
  rw [← add_assoc, add_comm γ δ, add_assoc]

theorem add_add_add_comm (γ δ ε ζ : GVec Q n) : γ + δ + (ε + ζ) = γ + ε + (δ + ζ) := by
  rw [add_assoc, add_left_comm δ ε ζ, ← add_assoc]

theorem le_add_of_zero_le {γ δ : GVec Q n} (h : zero ≤ γ) : δ ≤ γ + δ := by
  have := add_le_add h (le_refl δ); simpa using this

end GVec

namespace Tm

variable {Q : Type}

/-! ## Substitution laws for the rules' motives -/

/-- Substituting under `t · ↑` commutes with lifting a substitution. -/
theorem subst_under_up {m n : Nat} (B t : Tm Q (m + 1)) (σ : Subst Q m n) :
    (B.subst (under t)).subst (Subst.up σ)
      = (B.subst (Subst.up σ)).subst (under (t.subst (Subst.up σ))) := by
  simp only [subst_subst]
  congr 1; funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, _⟩ =>
    show (σ ⟨j, _⟩).wk = ((σ ⟨j, _⟩).wk).subst _
    rw [wk, subst_rename, rename_eq_subst]; rfl

/-- The same for `p · ↑↑`, under two binders. -/
theorem subst_shift₂_up {m n : Nat} (B : Tm Q (m + 1)) (p : Tm Q (m + 2)) (σ : Subst Q m n) :
    (B.subst (scons p shift₂)).subst (Subst.up (Subst.up σ))
      = (B.subst (Subst.up σ)).subst (scons (p.subst (Subst.up (Subst.up σ))) shift₂) := by
  simp only [subst_subst]
  congr 1; funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, _⟩ =>
    show (σ ⟨j, _⟩).wk.wk = ((σ ⟨j, _⟩).wk).subst _
    rw [wk, wk, subst_rename, rename_rename, rename_eq_subst]; rfl

/-- Instantiating after substituting under `t · ↑`. -/
theorem inst_under {n : Nat} (B t : Tm Q (n + 1)) (a : Tm Q n) :
    (B.subst (under t)).inst a = B.inst (t.inst a) := by
  simp only [inst, subst_subst]
  congr 1; funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

/-- What spread's body type becomes once both components are known. -/
theorem inst_spread {n : Nat} (B : Tm Q (n + 1)) (a₀ a₁ : Tm Q n) :
    ((B.subst (scons (.pair (.var 1) (.var 0)) shift₂)).subst
        (Subst.up (scons a₀ Subst.ids))).inst a₁
      = B.inst (.pair a₀ a₁) := by
  simp only [inst, subst_subst]
  congr 1; funext i; match i with
  | ⟨0, _⟩ =>
    show Tm.pair ((a₀.wk).subst (scons a₁ Subst.ids)) a₁ = Tm.pair a₀ a₁
    rw [show (a₀.wk).subst (scons a₁ Subst.ids) = a₀ from wk_inst a₀ a₁]
  | ⟨_ + 1, _⟩ => rfl

/-- Substituting into a shifted term skips the new variable. -/
@[simp] theorem wk_subst_scons {m n : Nat} (a : Tm Q m) (b : Tm Q n) (σ : Subst Q m n) :
    a.wk.subst (scons b σ) = a.subst σ := by
  rw [wk, subst_rename]; rfl

/-- The substitution of shifted variables is the shift. -/
@[simp] theorem subst_succ_eq_wk {n : Nat} (a : Tm Q n) :
    a.subst (fun i => .var i.succ) = a.wk := (rename_eq_subst a _).symm

/-- `↑` lifted under a binder, as a substitution. -/
theorem rename_up_succ {n : Nat} (a : Tm Q (n + 1)) :
    a.rename (Ren.up Fin.succ) = a.subst (Subst.up (fun i => .var i.succ)) := by
  rw [rename_eq_subst, ← up_ren]

theorem pi_under_subst {m n : Nat} (q : Q) (A : Tm Q m) (B t : Tm Q (m + 1)) (σ : Subst Q m n) :
    (Tm.pi q A (B.subst (under t))).subst σ
      = .pi q (A.subst σ) ((B.subst (Subst.up σ)).subst (under (t.subst (Subst.up σ)))) := by
  simp only [Tm.subst]; rw [subst_under_up]

theorem pi_shift₂_subst {m n : Nat} (q : Q) (A₂ : Tm Q (m + 1)) (B : Tm Q (m + 1))
    (p : Tm Q (m + 2)) (σ : Subst Q m n) :
    (Tm.pi q A₂ (B.subst (scons p shift₂))).subst (Subst.up σ)
      = .pi q (A₂.subst (Subst.up σ))
          ((B.subst (Subst.up σ)).subst (scons (p.subst (Subst.up (Subst.up σ))) shift₂)) := by
  simp only [Tm.subst]; rw [subst_shift₂_up]

/-- Renaming then instantiating with a variable: the context-conversion
substitution `#0 · ↑` after lifting `↑` is the identity. -/
theorem rename_up_succ_inst_var {n : Nat} (b : Tm Q (n + 1)) :
    (b.rename (Ren.up Fin.succ)).inst (.var 0) = b := by
  rw [inst, subst_rename]
  conv => rhs; rw [← subst_ids b]
  congr 1; funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

end Tm

end Gradc
