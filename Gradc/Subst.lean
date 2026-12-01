import Gradc.Fin
import Gradc.Syntax

/-!
# Renaming and substitution

Parallel renamings `Ren m n` and substitutions `Subst Q m n` map the `m`
variables of one scope to variables or terms of another. Going under a binder
lifts them with `up`, which is `scons` of the new variable onto the old map
shifted by one. The σ-calculus laws below are what every later proof reduces
substitution goals to: they compose, and the identity map is a unit.
-/

namespace Gradc

/-- A renaming from scope `m` to scope `n`. -/
abbrev Ren (m n : Nat) : Type := Fin m → Fin n

/-- A substitution from scope `m` to terms in scope `n`. -/
abbrev Subst (Q : Type) (m n : Nat) : Type := Fin m → Tm Q n

namespace Ren

variable {m n k : Nat}

/-- Lift a renaming under a binder. -/
def up (ρ : Ren m n) : Ren (m + 1) (n + 1) := scons 0 (fun i => (ρ i).succ)

@[simp] theorem up_zero (ρ : Ren m n) : up ρ 0 = 0 := rfl
@[simp] theorem up_succ (ρ : Ren m n) (i : Fin m) : up ρ i.succ = (ρ i).succ := rfl

@[simp] theorem up_id : up (fun i : Fin n => i) = fun i => i := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

theorem up_comp (ρ : Ren n k) (ξ : Ren m n) : up (fun i => ρ (ξ i)) = fun i => up ρ (up ξ i) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

end Ren

namespace Tm

variable {Q : Type}

/-- Apply a renaming. -/
def rename {m n : Nat} (ρ : Ren m n) : Tm Q m → Tm Q n
  | var i => var (ρ i)
  | type => type
  | unitTy => unitTy
  | unit => unit
  | letUnit a b M => letUnit (a.rename ρ) (b.rename ρ) (M.rename ρ)
  | pi q A B => pi q (A.rename ρ) (B.rename ρ.up)
  | lam q A a => lam q (A.rename ρ) (a.rename ρ.up)
  | app a b => app (a.rename ρ) (b.rename ρ)
  | boxTy q A => boxTy q (A.rename ρ)
  | box q a => box q (a.rename ρ)
  | letBox a b M => letBox (a.rename ρ) (b.rename ρ.up) (M.rename ρ)
  | sum A₁ A₂ => sum (A₁.rename ρ) (A₂.rename ρ)
  | inj₁ a => inj₁ (a.rename ρ)
  | inj₂ a => inj₂ (a.rename ρ)
  | case q a b₁ b₂ M => case q (a.rename ρ) (b₁.rename ρ) (b₂.rename ρ) (M.rename ρ)
  | sigma q A B => sigma q (A.rename ρ) (B.rename ρ.up)
  | pair a b => pair (a.rename ρ) (b.rename ρ)
  | spread a b M => spread (a.rename ρ) (b.rename ρ.up) (M.rename ρ)

/-- Shift a term into a scope with one more variable. -/
abbrev wk {n : Nat} (a : Tm Q n) : Tm Q (n + 1) := a.rename Fin.succ

end Tm

namespace Subst

variable {Q : Type} {m n : Nat}

/-- The identity substitution. -/
abbrev ids : Subst Q n n := Tm.var

/-- Lift a substitution under a binder. -/
def up (σ : Subst Q m n) : Subst Q (m + 1) (n + 1) := scons (Tm.var 0) (fun i => (σ i).wk)

@[simp] theorem up_zero (σ : Subst Q m n) : up σ 0 = Tm.var 0 := rfl
@[simp] theorem up_succ (σ : Subst Q m n) (i : Fin m) : up σ i.succ = (σ i).wk := rfl

end Subst

namespace Tm

variable {Q : Type}

/-- Apply a substitution. -/
def subst {m n : Nat} (σ : Subst Q m n) : Tm Q m → Tm Q n
  | var i => σ i
  | type => type
  | unitTy => unitTy
  | unit => unit
  | letUnit a b M => letUnit (a.subst σ) (b.subst σ) (M.subst σ)
  | pi q A B => pi q (A.subst σ) (B.subst σ.up)
  | lam q A a => lam q (A.subst σ) (a.subst σ.up)
  | app a b => app (a.subst σ) (b.subst σ)
  | boxTy q A => boxTy q (A.subst σ)
  | box q a => box q (a.subst σ)
  | letBox a b M => letBox (a.subst σ) (b.subst σ.up) (M.subst σ)
  | sum A₁ A₂ => sum (A₁.subst σ) (A₂.subst σ)
  | inj₁ a => inj₁ (a.subst σ)
  | inj₂ a => inj₂ (a.subst σ)
  | case q a b₁ b₂ M => case q (a.subst σ) (b₁.subst σ) (b₂.subst σ) (M.subst σ)
  | sigma q A B => sigma q (A.subst σ) (B.subst σ.up)
  | pair a b => pair (a.subst σ) (b.subst σ)
  | spread a b M => spread (a.subst σ) (b.subst σ.up) (M.subst σ)

/-- Instantiate the innermost variable: `b[a/x]`. -/
abbrev inst {n : Nat} (b : Tm Q (n + 1)) (a : Tm Q n) : Tm Q n := b.subst (scons a Subst.ids)

/-! ## Renaming laws -/

@[simp] theorem rename_id {n : Nat} (a : Tm Q n) : a.rename (fun i => i) = a := by
  induction a <;> simp_all [rename]

theorem rename_rename {m : Nat} (a : Tm Q m) :
    ∀ {n k : Nat} (ξ : Ren m n) (ρ : Ren n k),
      (a.rename ξ).rename ρ = a.rename (fun i => ρ (ξ i)) := by
  induction a <;> intros <;> simp_all [rename, Ren.up_comp]

/-! ## Substitution laws -/

theorem up_ids {n : Nat} : Subst.up (Subst.ids : Subst Q n n) = Subst.ids := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

@[simp] theorem subst_ids {n : Nat} (a : Tm Q n) : a.subst Subst.ids = a := by
  induction a <;> simp_all [subst, up_ids]

theorem up_ren {m n : Nat} (ρ : Ren m n) :
    Subst.up (fun i => (var (ρ i) : Tm Q n)) = fun i => var (Ren.up ρ i) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

/-- A renaming is the substitution of variables for variables. -/
theorem rename_eq_subst {m : Nat} (a : Tm Q m) :
    ∀ {n : Nat} (ρ : Ren m n), a.rename ρ = a.subst (fun i => var (ρ i)) := by
  induction a <;> intros <;> simp_all [rename, subst, up_ren]

theorem up_subst_ren {m n k : Nat} (σ : Subst Q n k) (ρ : Ren m n) :
    Subst.up (fun i => σ (ρ i)) = fun i => Subst.up σ (Ren.up ρ i) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

theorem subst_rename {m : Nat} (a : Tm Q m) :
    ∀ {n k : Nat} (ρ : Ren m n) (σ : Subst Q n k),
      (a.rename ρ).subst σ = a.subst (fun i => σ (ρ i)) := by
  induction a <;> intros <;> simp_all [rename, subst, up_subst_ren]

theorem up_ren_subst {m n k : Nat} (ρ : Ren n k) (σ : Subst Q m n) :
    Subst.up (fun i => (σ i).rename ρ) = fun i => (Subst.up σ i).rename (Ren.up ρ) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, h⟩ =>
    show ((σ ⟨j, _⟩).rename ρ).wk = ((σ ⟨j, _⟩).wk).rename (Ren.up ρ)
    simp only [wk, rename_rename]; rfl

theorem rename_subst {m : Nat} (a : Tm Q m) :
    ∀ {n k : Nat} (σ : Subst Q m n) (ρ : Ren n k),
      (a.subst σ).rename ρ = a.subst (fun i => (σ i).rename ρ) := by
  induction a <;> intros <;> simp_all [rename, subst, up_ren_subst]

theorem up_subst_subst {m n k : Nat} (σ : Subst Q n k) (τ : Subst Q m n) :
    Subst.up (fun i => (τ i).subst σ) = fun i => (Subst.up τ i).subst (Subst.up σ) := by
  funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, h⟩ =>
    show ((τ ⟨j, _⟩).subst σ).wk = ((τ ⟨j, _⟩).wk).subst (Subst.up σ)
    simp only [wk, rename_subst, subst_rename]; rfl

theorem subst_subst {m : Nat} (a : Tm Q m) :
    ∀ {n k : Nat} (τ : Subst Q m n) (σ : Subst Q n k),
      (a.subst τ).subst σ = a.subst (fun i => (τ i).subst σ) := by
  induction a <;> intros <;> simp_all [subst, up_subst_subst]

/-! ## Single-variable instantiation -/

@[simp] theorem wk_inst {n : Nat} (a b : Tm Q n) : a.wk.inst b = a := by
  simp [inst, wk, subst_rename]

theorem subst_inst {m n : Nat} (b : Tm Q (m + 1)) (a : Tm Q m) (σ : Subst Q m n) :
    (b.inst a).subst σ = (b.subst (Subst.up σ)).inst (a.subst σ) := by
  simp only [inst, subst_subst]
  congr 1; funext i; match i with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, _⟩ =>
    show σ ⟨j, _⟩ = ((σ ⟨j, _⟩).wk).subst _
    simp [wk, subst_rename]

theorem rename_inst {m n : Nat} (b : Tm Q (m + 1)) (a : Tm Q m) (ρ : Ren m n) :
    (b.inst a).rename ρ = (b.rename (Ren.up ρ)).inst (a.rename ρ) := by
  simp only [rename_eq_subst, subst_inst, up_ren]

theorem wk_subst {m n : Nat} (a : Tm Q m) (σ : Subst Q m n) :
    (a.subst σ).wk = a.wk.subst (Subst.up σ) := by
  simp only [wk, rename_subst, subst_rename]; rfl

end Tm

end Gradc
