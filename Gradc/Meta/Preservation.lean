import Gradc.Meta.Inversion

/-!
# Regularity and preservation

The artifact's Lemma 7.1, that the type of a typed term is a type, and its
Lemma 7.4, that a step keeps the type and does not raise the grades, both
assuming `ConvLaws R`.
-/

namespace Gradc

variable {Q : Type}

/-- A step of a renamed term is the renaming of a step. -/
theorem Step.rename_inv {n : Nat} {s t : Tm Q n} (hs : Step s t) :
    ∀ {m : Nat} (ρ : Ren m n) (x : Tm Q m), x.rename ρ = s →
      ∃ x', Step x x' ∧ t = x'.rename ρ := by
  induction hs with
  | appCong _ ih =>
    intro _ ρ x hx
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Tm.rename_eq_app hx
    obtain ⟨a', hs, rfl⟩ := ih ρ a rfl
    exact ⟨_, .appCong hs, rfl⟩
  | beta =>
    intro _ ρ x hx
    obtain ⟨f, b, rfl, hf, rfl⟩ := Tm.rename_eq_app hx
    obtain ⟨A, a, rfl, rfl, rfl⟩ := Tm.rename_eq_lam hf.symm
    exact ⟨_, .beta, (Tm.rename_inst a b ρ).symm⟩
  | unitCong _ ih =>
    intro _ ρ x hx
    obtain ⟨a, b, M, rfl, rfl, rfl, rfl⟩ := Tm.rename_eq_letUnit hx
    obtain ⟨a', hs, rfl⟩ := ih ρ a rfl
    exact ⟨_, .unitCong hs, rfl⟩
  | unitBeta =>
    intro _ ρ x hx
    obtain ⟨u, b, M, rfl, hu, rfl, rfl⟩ := Tm.rename_eq_letUnit hx
    obtain rfl := Tm.rename_eq_unit hu.symm
    exact ⟨_, .unitBeta, rfl⟩
  | boxCong _ ih =>
    intro _ ρ x hx
    obtain ⟨a, b, M, rfl, rfl, rfl, rfl⟩ := Tm.rename_eq_letBox hx
    obtain ⟨a', hs, rfl⟩ := ih ρ a rfl
    exact ⟨_, .boxCong hs, rfl⟩
  | boxBeta =>
    intro _ ρ x hx
    obtain ⟨u, b, M, rfl, hu, rfl, rfl⟩ := Tm.rename_eq_letBox hx
    obtain ⟨a, rfl, rfl⟩ := Tm.rename_eq_box hu.symm
    exact ⟨_, .boxBeta, (Tm.rename_inst b a ρ).symm⟩
  | caseCong _ ih =>
    intro _ ρ x hx
    obtain ⟨a, b₁, b₂, M, rfl, rfl, rfl, rfl, rfl⟩ := Tm.rename_eq_case hx
    obtain ⟨a', hs, rfl⟩ := ih ρ a rfl
    exact ⟨_, .caseCong hs, rfl⟩
  | case₁Beta =>
    intro _ ρ x hx
    obtain ⟨u, b₁, b₂, M, rfl, hu, rfl, rfl, rfl⟩ := Tm.rename_eq_case hx
    obtain ⟨a, rfl, rfl⟩ := Tm.rename_eq_inj₁ hu.symm
    exact ⟨_, .case₁Beta, rfl⟩
  | case₂Beta =>
    intro _ ρ x hx
    obtain ⟨u, b₁, b₂, M, rfl, hu, rfl, rfl, rfl⟩ := Tm.rename_eq_case hx
    obtain ⟨a, rfl, rfl⟩ := Tm.rename_eq_inj₂ hu.symm
    exact ⟨_, .case₂Beta, rfl⟩
  | spreadCong _ ih =>
    intro _ ρ x hx
    obtain ⟨a, b, M, rfl, rfl, rfl, rfl⟩ := Tm.rename_eq_spread hx
    obtain ⟨a', hs, rfl⟩ := ih ρ a rfl
    exact ⟨_, .spreadCong hs, rfl⟩
  | spreadBeta =>
    intro _ ρ x hx
    obtain ⟨u, b, M, rfl, hu, rfl, rfl⟩ := Tm.rename_eq_spread hx
    obtain ⟨a₀, a₁, rfl, rfl, rfl⟩ := Tm.rename_eq_pair hu.symm
    refine ⟨.app (b.inst a₀) a₁, .spreadBeta, ?_⟩
    show _ = Tm.app ((b.inst a₀).rename ρ) (a₁.rename ρ)
    rw [Tm.rename_inst]

variable [POSemiring Q] {R : Conv Q}

open POSemiring

variable (hR : ConvLaws R)
include hR

/-- Lemma 7.1: the type of a typed term is a type. -/
theorem Typing.regularity {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {a A : Tm Q n}
    (h : Typing R Δ γ a A) : ∃ γ', Typing R Δ γ' A .type := by
  induction h with
  | sub _ _ ih => exact ih
  | type => exact ⟨_, .type⟩
  | var hA _ => exact ⟨_, .weak hA hA⟩
  | weak _ hA ih _ => obtain ⟨_, hB⟩ := ih; exact ⟨_, .weak hB hA⟩
  | pi hA _ _ _ => exact hA.ctx_type
  | lam _ hA ih _ =>
    obtain ⟨γ', hB⟩ := ih
    rw [← GVec.cons_head_tail γ'] at hB
    exact ⟨_, .pi hA hB⟩
  | app _ hb ih _ =>
    obtain ⟨_, hP⟩ := ih
    obtain ⟨_, _, _, _, hB⟩ := hP.pi_inv hR rfl
    exact ⟨_, hB.inst hR hb⟩
  | conv _ hB _ _ _ => exact ⟨_, hB⟩
  | unitTy => exact ⟨_, .type⟩
  | unit => exact ⟨_, .unitTy⟩
  | letUnit ha _ hB _ _ _ => exact ⟨_, hB.inst hR ha⟩
  | boxTy hA _ => exact hA.ctx_type
  | box _ ih => obtain ⟨_, hA⟩ := ih; exact ⟨_, .boxTy hA⟩
  | letBox ha _ hB _ _ _ => exact ⟨_, hB.inst hR ha⟩
  | sum hA _ _ _ => exact hA.ctx_type
  | inj₁ _ hA₂ ih _ => obtain ⟨_, hA₁⟩ := ih; exact ⟨_, .sum hA₁ hA₂⟩
  | inj₂ _ hA₁ ih _ => obtain ⟨_, hA₂⟩ := ih; exact ⟨_, .sum hA₁ hA₂⟩
  | case _ ha _ _ hB _ _ _ _ => exact ⟨_, hB.inst hR ha⟩
  | sigma hA _ _ _ => exact hA.ctx_type
  | pair _ _ hB ih _ _ => obtain ⟨_, hA⟩ := ih; exact ⟨_, .sigma hA hB⟩
  | spread ha _ hB _ _ _ => exact ⟨_, hB.inst hR ha⟩

/-- A step of an eliminator's scrutinee changes its result type by
conversion only. -/
theorem Typing.conv_scrutinee {n : Nat} {Δ : Ctx Q n} {γ γ₃ : GVec Q n} {r : Q}
    {a a' e : Tm Q n} {A : Tm Q n} {B : Tm Q (n + 1)}
    (he : Typing R Δ γ e (B.inst a')) (hB : Typing R (.snoc Δ A) (.cons r γ₃) B .type)
    {γa : GVec Q n} (ha : Typing R Δ γa a A) (hs : Step a a') :
    Typing R Δ γ e (B.inst a) :=
  .conv he (hB.inst hR ha) (hR.inst_arg B (hR.symm (hR.step hs)))

/-- Lemma 7.4: a step keeps the type, at the same grades. -/
theorem Typing.preservation {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {a A : Tm Q n}
    (h : Typing R Δ γ a A) : ∀ {a' : Tm Q n}, Step a a' → Typing R Δ γ a' A := by
  induction h with
  | sub _ hle ih => exact fun hs => .sub (ih hs) hle
  | conv _ hB hAB ih _ => exact fun hs => .conv (ih hs) hB hAB
  | weak _ hC ih _ =>
    intro _ hs
    obtain ⟨_, hs', rfl⟩ := hs.rename_inv Fin.succ _ rfl
    exact .weak (ih hs') hC
  | @app _ Δ γ₁ γ₂ q f b A B hf hb ihf _ =>
    intro _ hs
    cases hs with
    | appCong hs' => exact .app (ihf hs') hb
    | beta =>
      obtain ⟨γ', _, B', hle, hbody, hA', hc⟩ := hf.lam_inv hR rfl
      obtain ⟨rfl, hcA, hcB⟩ := hR.pi_inj hc
      obtain ⟨_, hP⟩ := hf.regularity hR
      obtain ⟨_, _, _, _, hB⟩ := hP.pi_inv hR rfl
      have hres := hbody.inst hR (.conv hb hA' (hR.symm hcA))
      exact .conv (.sub hres (GVec.add_le_add hle (GVec.le_refl _)))
        (hB.inst hR hb) (hR.subst _ hcB)
  | letUnit ha hb hB iha _ _ =>
    intro _ hs
    cases hs with
    | unitCong hs' => exact (Typing.letUnit (iha hs') hb hB).conv_scrutinee hR hB ha hs'
    | unitBeta => exact .sub hb (GVec.le_add_of_zero_le (ha.unit_inv hR rfl).1)
  | @letBox _ Δ γ₁ γ₂ γ₃ q r a A b B ha hb hB iha _ _ =>
    intro _ hs
    cases hs with
    | boxCong hs' => exact (Typing.letBox (iha hs') hb hB).conv_scrutinee hR hB ha hs'
    | @boxBeta q' a₀ _ _ =>
      obtain ⟨γ', A', hle, ha₀, hc⟩ := ha.box_inv hR rfl
      obtain ⟨rfl, hcA⟩ := hR.boxTy_inj hc
      obtain ⟨_, hT⟩ := ha.regularity hR
      obtain ⟨_, hA⟩ := hT.boxTy_inv rfl
      have hres := hb.inst hR (.conv ha₀ hA hcA)
      rw [Tm.inst_under] at hres
      refine .sub hres ?_
      rw [GVec.add_comm γ₁ γ₂]
      exact GVec.add_le_add (GVec.le_refl _) hle
  | @case _ Δ γ₁ γ₂ γ₃ q r a b₁ b₂ A₁ A₂ B hq ha hb₁ hb₂ hB iha _ _ _ =>
    intro _ hs
    cases hs with
    | caseCong hs' => exact (Typing.case hq (iha hs') hb₁ hb₂ hB).conv_scrutinee hR hB ha hs'
    | @case₁Beta _ a₀ _ _ _ =>
      obtain ⟨γ', A₁', _, hle, ha₀, hc⟩ := ha.inj₁_inv hR rfl
      obtain ⟨hcA, _⟩ := hR.sum_inj hc
      obtain ⟨_, hT⟩ := ha.regularity hR
      obtain ⟨_, _, hA₁, _⟩ := hT.sum_inv rfl
      have hres := Typing.app hb₁ (.conv ha₀ hA₁ hcA)
      rw [Tm.inst_under] at hres
      refine .sub hres ?_
      rw [GVec.add_comm _ γ₂]
      exact GVec.add_le_add (GVec.le_refl _) (GVec.smul_le_smul q hle)
    | @case₂Beta _ a₀ _ _ _ =>
      obtain ⟨γ', _, A₂', hle, ha₀, hc⟩ := ha.inj₂_inv hR rfl
      obtain ⟨_, hcA⟩ := hR.sum_inj hc
      obtain ⟨_, hT⟩ := ha.regularity hR
      obtain ⟨_, _, _, hA₂⟩ := hT.sum_inv rfl
      have hres := Typing.app hb₂ (.conv ha₀ hA₂ hcA)
      rw [Tm.inst_under] at hres
      refine .sub hres ?_
      rw [GVec.add_comm _ γ₂]
      exact GVec.add_le_add (GVec.le_refl _) (GVec.smul_le_smul q hle)
  | @spread _ Δ γ₁ γ₂ γ₃ q r a A₁ A₂ B b ha hb hB iha _ _ =>
    intro _ hs
    cases hs with
    | spreadCong hs' => exact (Typing.spread (iha hs') hb hB).conv_scrutinee hR hB ha hs'
    | @spreadBeta a₀ a₁ _ _ =>
      obtain ⟨_, γa, γb, A', B', hle, ha₀, ha₁, hc⟩ := ha.pair_inv hR rfl
      obtain ⟨rfl, hcA, hcB⟩ := hR.sigma_inj hc
      obtain ⟨_, hT⟩ := ha.regularity hR
      obtain ⟨_, _, _, hA₁, hA₂⟩ := hT.sigma_inv hR rfl
      have ha₀' : Typing R Δ γa a₀ A₁ := .conv ha₀ hA₁ hcA
      have hf := hb.inst hR ha₀'
      have ha₁' : Typing R Δ γb a₁ (A₂.inst a₀) :=
        .conv ha₁ (hA₂.inst hR ha₀') (hR.subst _ hcB)
      have hres := Typing.app hf ha₁'
      rw [Tm.inst_spread] at hres
      refine .sub hres ?_
      rw [GVec.one_smul, GVec.add_assoc, GVec.add_comm γ₁ γ₂]
      exact GVec.add_le_add (GVec.le_refl _) hle
  | _ => intro _ hs; cases hs

end Gradc
