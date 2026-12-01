import Gradc.Meta.Subst

/-!
# Inversion

What a typing derivation of each form says about its parts. Each lemma is an
induction on typing: T-sub and T-conv pass through, T-weak needs the form to
come back out of a renaming, and the form's own rule gives the result.
-/

namespace Gradc

variable {Q : Type}

namespace Tm

/-! ## Inverting a renaming -/

variable {m n : Nat} {ρ : Ren m n} {x : Tm Q m}

theorem rename_eq_unit (h : x.rename ρ = .unit) : x = .unit := by
  cases x <;> simp_all [rename]

theorem rename_eq_pi {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)} (h : x.rename ρ = .pi q A B) :
    ∃ A' B', x = .pi q A' B' ∧ A = A'.rename ρ ∧ B = B'.rename (Ren.up ρ) := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_sigma {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)}
    (h : x.rename ρ = .sigma q A B) :
    ∃ A' B', x = .sigma q A' B' ∧ A = A'.rename ρ ∧ B = B'.rename (Ren.up ρ) := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_lam {q : Q} {A : Tm Q n} {a : Tm Q (n + 1)} (h : x.rename ρ = .lam q A a) :
    ∃ A' a', x = .lam q A' a' ∧ A = A'.rename ρ ∧ a = a'.rename (Ren.up ρ) := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_boxTy {q : Q} {A : Tm Q n} (h : x.rename ρ = .boxTy q A) :
    ∃ A', x = .boxTy q A' ∧ A = A'.rename ρ := by
  cases x <;> simp_all [rename]

theorem rename_eq_box {q : Q} {a : Tm Q n} (h : x.rename ρ = .box q a) :
    ∃ a', x = .box q a' ∧ a = a'.rename ρ := by
  cases x <;> simp_all [rename]

theorem rename_eq_sum {A₁ A₂ : Tm Q n} (h : x.rename ρ = .sum A₁ A₂) :
    ∃ A₁' A₂', x = .sum A₁' A₂' ∧ A₁ = A₁'.rename ρ ∧ A₂ = A₂'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_inj₁ {a : Tm Q n} (h : x.rename ρ = .inj₁ a) :
    ∃ a', x = .inj₁ a' ∧ a = a'.rename ρ := by
  cases x <;> simp_all [rename]

theorem rename_eq_inj₂ {a : Tm Q n} (h : x.rename ρ = .inj₂ a) :
    ∃ a', x = .inj₂ a' ∧ a = a'.rename ρ := by
  cases x <;> simp_all [rename]

theorem rename_eq_pair {a b : Tm Q n} (h : x.rename ρ = .pair a b) :
    ∃ a' b', x = .pair a' b' ∧ a = a'.rename ρ ∧ b = b'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_app {a b : Tm Q n} (h : x.rename ρ = .app a b) :
    ∃ a' b', x = .app a' b' ∧ a = a'.rename ρ ∧ b = b'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_letUnit {a b M : Tm Q n} (h : x.rename ρ = .letUnit a b M) :
    ∃ a' b' M', x = .letUnit a' b' M' ∧ a = a'.rename ρ ∧ b = b'.rename ρ ∧
      M = M'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem rename_eq_letBox {a M : Tm Q n} {b : Tm Q (n + 1)} (h : x.rename ρ = .letBox a b M) :
    ∃ a' b' M', x = .letBox a' b' M' ∧ a = a'.rename ρ ∧ b = b'.rename (Ren.up ρ) ∧
      M = M'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem rename_eq_case {q : Q} {a b₁ b₂ M : Tm Q n} (h : x.rename ρ = .case q a b₁ b₂ M) :
    ∃ a' b₁' b₂' M', x = .case q a' b₁' b₂' M' ∧ a = a'.rename ρ ∧ b₁ = b₁'.rename ρ ∧
      b₂ = b₂'.rename ρ ∧ M = M'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem rename_eq_spread {a M : Tm Q n} {b : Tm Q (n + 1)} (h : x.rename ρ = .spread a b M) :
    ∃ a' b' M', x = .spread a' b' M' ∧ a = a'.rename ρ ∧ b = b'.rename (Ren.up ρ) ∧
      M = M'.rename ρ := by
  cases x <;> simp [rename] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem isType_rename (h : IsType (x.rename ρ)) : IsType x := by
  cases x <;> (simp only [rename] at h; cases h) <;> constructor

end Tm

variable [POSemiring Q] {R : Conv Q}

open POSemiring

/-! ## The context -/

/-- A context that types anything types `★ : ★`. -/
theorem Typing.ctx_type {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {a A : Tm Q n}
    (h : Typing R Δ γ a A) : ∃ γ', Typing R Δ γ' .type .type := by
  induction h with
  | sub _ _ ih => exact ih
  | type => exact ⟨_, .type⟩
  | var hA ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .weak h hA⟩
  | weak _ hA ih _ => obtain ⟨_, h⟩ := ih; exact ⟨_, .weak h hA⟩
  | pi _ _ ih _ => exact ih
  | lam _ _ _ ih => exact ih
  | app _ _ ih _ => exact ih
  | conv _ _ _ ih _ => exact ih
  | unitTy => exact ⟨_, .type⟩
  | unit => exact ⟨_, .type⟩
  | letUnit _ _ _ ih _ _ => exact ih
  | boxTy _ ih => exact ih
  | box _ ih => exact ih
  | letBox _ _ _ ih _ _ => exact ih
  | sum _ _ ih _ => exact ih
  | inj₁ _ _ ih _ => exact ih
  | inj₂ _ _ ih _ => exact ih
  | case _ _ _ _ _ ih _ _ _ => exact ih
  | sigma _ _ ih _ => exact ih
  | pair _ _ _ ih _ _ => exact ih
  | spread _ _ _ ih _ _ => exact ih

variable (hR : ConvLaws R)
include hR

/-! ## Types -/

theorem Typing.isType_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) : IsType t → R .type T := by
  induction h with
  | sub _ _ ih => exact ih
  | conv _ _ hAB ih _ => exact fun ht => hR.trans (ih ht) hAB
  | weak _ _ ih _ => exact fun ht => hR.wk (ih (Tm.isType_rename ht))
  | type => exact fun _ => hR.refl _
  | unitTy => exact fun _ => hR.refl _
  | pi _ _ _ _ => exact fun _ => hR.refl _
  | boxTy _ _ => exact fun _ => hR.refl _
  | sum _ _ _ _ => exact fun _ => hR.refl _
  | sigma _ _ _ _ => exact fun _ => hR.refl _
  | _ => intro ht; cases ht

theorem Typing.pi_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)}, t = .pi q A B →
      ∃ γ₁ r γ₂, Typing R Δ γ₁ A .type ∧ Typing R (.snoc Δ A) (.cons r γ₂) B .type := by
  induction h with
  | sub _ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | weak _ hC ih _ =>
    intro q A B heq
    obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := Tm.rename_eq_pi heq
    obtain ⟨_, _, _, hA, hB⟩ := ih rfl
    exact ⟨_, _, _, .weak hA hC, hB.weaken_under hR hC⟩
  | pi hA hB _ _ => intro _ _ _ heq; cases heq; exact ⟨_, _, _, hA, hB⟩
  | _ => intro _ _ _ heq; cases heq

theorem Typing.sigma_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)}, t = .sigma q A B →
      ∃ γ₁ r γ₂, Typing R Δ γ₁ A .type ∧ Typing R (.snoc Δ A) (.cons r γ₂) B .type := by
  induction h with
  | sub _ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | weak _ hC ih _ =>
    intro q A B heq
    obtain ⟨A₀, B₀, rfl, rfl, rfl⟩ := Tm.rename_eq_sigma heq
    obtain ⟨_, _, _, hA, hB⟩ := ih rfl
    exact ⟨_, _, _, .weak hA hC, hB.weaken_under hR hC⟩
  | sigma hA hB _ _ => intro _ _ _ heq; cases heq; exact ⟨_, _, _, hA, hB⟩
  | _ => intro _ _ _ heq; cases heq

omit hR in
theorem Typing.boxTy_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {q : Q} {A : Tm Q n}, t = .boxTy q A → ∃ γ', Typing R Δ γ' A .type := by
  induction h with
  | sub _ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | weak _ hC ih _ =>
    intro q A heq
    obtain ⟨A₀, rfl, rfl⟩ := Tm.rename_eq_boxTy heq
    obtain ⟨_, hA⟩ := ih rfl
    exact ⟨_, .weak hA hC⟩
  | boxTy hA _ => intro _ _ heq; cases heq; exact ⟨_, hA⟩
  | _ => intro _ _ heq; cases heq

omit hR in
theorem Typing.sum_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {A₁ A₂ : Tm Q n}, t = .sum A₁ A₂ →
      ∃ γ₁ γ₂, Typing R Δ γ₁ A₁ .type ∧ Typing R Δ γ₂ A₂ .type := by
  induction h with
  | sub _ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | weak _ hC ih _ =>
    intro A₁ A₂ heq
    obtain ⟨A₁', A₂', rfl, rfl, rfl⟩ := Tm.rename_eq_sum heq
    obtain ⟨_, _, h₁, h₂⟩ := ih rfl
    exact ⟨_, _, .weak h₁ hC, .weak h₂ hC⟩
  | sum h₁ h₂ _ _ => intro _ _ heq; cases heq; exact ⟨_, _, h₁, h₂⟩
  | _ => intro _ _ heq; cases heq

/-! ## Values -/

theorem Typing.unit_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) : t = .unit → GVec.zero ≤ γ ∧ R .unitTy T := by
  induction h with
  | sub _ hle ih => exact fun heq => ⟨GVec.le_trans (ih heq).1 hle, (ih heq).2⟩
  | conv _ _ hAB ih _ => exact fun heq => ⟨(ih heq).1, hR.trans (ih heq).2 hAB⟩
  | weak _ _ ih _ =>
    intro heq
    obtain rfl := Tm.rename_eq_unit heq
    obtain ⟨h0, hc⟩ := ih rfl
    refine ⟨?_, hR.wk hc⟩
    rw [← GVec.cons_zero_zero]
    exact GVec.cons_le_cons.mpr ⟨le_refl _, h0⟩
  | unit => exact fun _ => ⟨fun i => i.elim0, hR.refl _⟩
  | _ => intro heq; cases heq

theorem Typing.lam_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {q : Q} {A : Tm Q n} {a : Tm Q (n + 1)}, t = .lam q A a →
      ∃ γ' γA B, γ' ≤ γ ∧ Typing R (.snoc Δ A) (.cons q γ') a B ∧
        Typing R Δ γA A .type ∧ R (.pi q A B) T := by
  induction h with
  | sub _ hle ih =>
    intro _ _ _ heq
    obtain ⟨_, _, _, hle', ha, hA, hc⟩ := ih heq
    exact ⟨_, _, _, GVec.le_trans hle' hle, ha, hA, hc⟩
  | conv _ _ hAB ih _ =>
    intro _ _ _ heq
    obtain ⟨_, _, _, hle, ha, hA, hc⟩ := ih heq
    exact ⟨_, _, _, hle, ha, hA, hR.trans hc hAB⟩
  | weak _ hC ih _ =>
    intro q A a heq
    obtain ⟨A₀, a₀, rfl, rfl, rfl⟩ := Tm.rename_eq_lam heq
    obtain ⟨_, _, _, hle, ha, hA, hc⟩ := ih rfl
    exact ⟨_, _, _, GVec.cons_le_cons.mpr ⟨le_refl _, hle⟩, ha.weaken_under hR hC,
      .weak hA hC, hR.wk hc⟩
  | lam ha hA _ _ =>
    intro _ _ _ heq; cases heq
    exact ⟨_, _, _, GVec.le_refl _, ha, hA, hR.refl _⟩
  | _ => intro _ _ _ heq; cases heq

theorem Typing.box_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {q : Q} {a : Tm Q n}, t = .box q a →
      ∃ γ' A, q * γ' ≤ γ ∧ Typing R Δ γ' a A ∧ R (.boxTy q A) T := by
  induction h with
  | sub _ hle ih =>
    intro _ _ heq
    obtain ⟨_, _, hle', ha, hc⟩ := ih heq
    exact ⟨_, _, GVec.le_trans hle' hle, ha, hc⟩
  | conv _ _ hAB ih _ =>
    intro _ _ heq
    obtain ⟨_, _, hle, ha, hc⟩ := ih heq
    exact ⟨_, _, hle, ha, hR.trans hc hAB⟩
  | weak _ hC ih _ =>
    intro q a heq
    obtain ⟨a₀, rfl, rfl⟩ := Tm.rename_eq_box heq
    obtain ⟨_, _, hle, ha, hc⟩ := ih rfl
    refine ⟨_, _, ?_, .weak ha hC, hR.wk hc⟩
    rw [GVec.smul_cons, mul_zero']
    exact GVec.cons_le_cons.mpr ⟨le_refl _, hle⟩
  | box ha _ => intro _ _ heq; cases heq; exact ⟨_, _, GVec.le_refl _, ha, hR.refl _⟩
  | _ => intro _ _ heq; cases heq

theorem Typing.inj₁_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {a : Tm Q n}, t = .inj₁ a →
      ∃ γ' A₁ A₂, γ' ≤ γ ∧ Typing R Δ γ' a A₁ ∧ R (.sum A₁ A₂) T := by
  induction h with
  | sub _ hle ih =>
    intro _ heq
    obtain ⟨_, _, _, hle', ha, hc⟩ := ih heq
    exact ⟨_, _, _, GVec.le_trans hle' hle, ha, hc⟩
  | conv _ _ hAB ih _ =>
    intro _ heq
    obtain ⟨_, _, _, hle, ha, hc⟩ := ih heq
    exact ⟨_, _, _, hle, ha, hR.trans hc hAB⟩
  | weak _ hC ih _ =>
    intro a heq
    obtain ⟨a₀, rfl, rfl⟩ := Tm.rename_eq_inj₁ heq
    obtain ⟨_, _, _, hle, ha, hc⟩ := ih rfl
    exact ⟨_, _, _, GVec.cons_le_cons.mpr ⟨le_refl _, hle⟩, .weak ha hC, hR.wk hc⟩
  | inj₁ ha _ _ _ => intro _ heq; cases heq; exact ⟨_, _, _, GVec.le_refl _, ha, hR.refl _⟩
  | _ => intro _ heq; cases heq

theorem Typing.inj₂_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {a : Tm Q n}, t = .inj₂ a →
      ∃ γ' A₁ A₂, γ' ≤ γ ∧ Typing R Δ γ' a A₂ ∧ R (.sum A₁ A₂) T := by
  induction h with
  | sub _ hle ih =>
    intro _ heq
    obtain ⟨_, _, _, hle', ha, hc⟩ := ih heq
    exact ⟨_, _, _, GVec.le_trans hle' hle, ha, hc⟩
  | conv _ _ hAB ih _ =>
    intro _ heq
    obtain ⟨_, _, _, hle, ha, hc⟩ := ih heq
    exact ⟨_, _, _, hle, ha, hR.trans hc hAB⟩
  | weak _ hC ih _ =>
    intro a heq
    obtain ⟨a₀, rfl, rfl⟩ := Tm.rename_eq_inj₂ heq
    obtain ⟨_, _, _, hle, ha, hc⟩ := ih rfl
    exact ⟨_, _, _, GVec.cons_le_cons.mpr ⟨le_refl _, hle⟩, .weak ha hC, hR.wk hc⟩
  | inj₂ ha _ _ _ => intro _ heq; cases heq; exact ⟨_, _, _, GVec.le_refl _, ha, hR.refl _⟩
  | _ => intro _ heq; cases heq

theorem Typing.pair_inv {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {t T : Tm Q n}
    (h : Typing R Δ γ t T) :
    ∀ {a b : Tm Q n}, t = .pair a b →
      ∃ (q : Q) (γa γb : GVec Q n) (A : Tm Q n) (B : Tm Q (n + 1)), q * γa + γb ≤ γ ∧
        Typing R Δ γa a A ∧ Typing R Δ γb b (B.inst a) ∧ R (.sigma q A B) T := by
  induction h with
  | sub _ hle ih =>
    intro _ _ heq
    obtain ⟨_, _, _, _, _, hle', ha, hb, hc⟩ := ih heq
    exact ⟨_, _, _, _, _, GVec.le_trans hle' hle, ha, hb, hc⟩
  | conv _ _ hAB ih _ =>
    intro _ _ heq
    obtain ⟨_, _, _, _, _, hle, ha, hb, hc⟩ := ih heq
    exact ⟨_, _, _, _, _, hle, ha, hb, hR.trans hc hAB⟩
  | weak _ hC ih _ =>
    intro a b heq
    obtain ⟨a₀, b₀, rfl, rfl, rfl⟩ := Tm.rename_eq_pair heq
    obtain ⟨_, _, _, _, B, hle, ha, hb, hc⟩ := ih rfl
    have hb' := Typing.weak hb hC
    simp only [Tm.wk, Tm.rename_inst] at hb'
    refine ⟨_, _, _, _, B.rename (Ren.up Fin.succ), ?_, .weak ha hC, hb', hR.wk hc⟩
    simp only [GVec.smul_cons, GVec.cons_add_cons, mul_zero', zero_add']
    exact GVec.cons_le_cons.mpr ⟨le_refl _, hle⟩
  | pair ha hb _ _ _ _ =>
    intro _ _ heq; cases heq
    exact ⟨_, _, _, _, _, GVec.le_refl _, ha, hb, hR.refl _⟩
  | _ => intro _ _ heq; cases heq

end Gradc
