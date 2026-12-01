import Gradc.Meta.Inversion

/-!
# Progress

The artifact's Lemma 7.5: a typed term in a scope with no variables is a value
or steps. A value's form is known from its type through `ConvLaws.consistent`.
-/

namespace Gradc

variable {Q : Type} [POSemiring Q] {R : Conv Q}

variable (hR : ConvLaws R)
include hR

section Canonical

variable {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {v : Tm Q n}

theorem Typing.canonical_pi {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)}
    (h : Typing R Δ γ v (.pi q A B)) (hv : Value v) : ∃ q' A' b, v = .lam q' A' b := by
  cases hv with
  | ty ht => cases hR.consistent (h.isType_inv hR ht) (.ty .type) (.ty .pi)
  | unit => cases hR.consistent (h.unit_inv hR rfl).2 (.ty .unitTy) (.ty .pi)
  | lam => exact ⟨_, _, _, rfl⟩
  | box =>
    obtain ⟨_, _, _, _, hc⟩ := h.box_inv hR rfl
    cases hR.consistent hc (.ty .boxTy) (.ty .pi)
  | inj₁ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₁_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .pi)
  | inj₂ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₂_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .pi)
  | pair =>
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := h.pair_inv hR rfl
    cases hR.consistent hc (.ty .sigma) (.ty .pi)

theorem Typing.canonical_unitTy (h : Typing R Δ γ v .unitTy) (hv : Value v) : v = .unit := by
  cases hv with
  | ty ht => cases hR.consistent (h.isType_inv hR ht) (.ty .type) (.ty .unitTy)
  | unit => rfl
  | lam =>
    obtain ⟨_, _, _, _, _, _, hc⟩ := h.lam_inv hR rfl
    cases hR.consistent hc (.ty .pi) (.ty .unitTy)
  | box =>
    obtain ⟨_, _, _, _, hc⟩ := h.box_inv hR rfl
    cases hR.consistent hc (.ty .boxTy) (.ty .unitTy)
  | inj₁ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₁_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .unitTy)
  | inj₂ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₂_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .unitTy)
  | pair =>
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := h.pair_inv hR rfl
    cases hR.consistent hc (.ty .sigma) (.ty .unitTy)

theorem Typing.canonical_boxTy {q : Q} {A : Tm Q n}
    (h : Typing R Δ γ v (.boxTy q A)) (hv : Value v) : ∃ q' a, v = .box q' a := by
  cases hv with
  | ty ht => cases hR.consistent (h.isType_inv hR ht) (.ty .type) (.ty .boxTy)
  | unit => cases hR.consistent (h.unit_inv hR rfl).2 (.ty .unitTy) (.ty .boxTy)
  | lam =>
    obtain ⟨_, _, _, _, _, _, hc⟩ := h.lam_inv hR rfl
    cases hR.consistent hc (.ty .pi) (.ty .boxTy)
  | box => exact ⟨_, _, rfl⟩
  | inj₁ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₁_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .boxTy)
  | inj₂ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₂_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .boxTy)
  | pair =>
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := h.pair_inv hR rfl
    cases hR.consistent hc (.ty .sigma) (.ty .boxTy)

theorem Typing.canonical_sum {A₁ A₂ : Tm Q n}
    (h : Typing R Δ γ v (.sum A₁ A₂)) (hv : Value v) :
    ∃ a, v = .inj₁ a ∨ v = .inj₂ a := by
  cases hv with
  | ty ht => cases hR.consistent (h.isType_inv hR ht) (.ty .type) (.ty .sum)
  | unit => cases hR.consistent (h.unit_inv hR rfl).2 (.ty .unitTy) (.ty .sum)
  | lam =>
    obtain ⟨_, _, _, _, _, _, hc⟩ := h.lam_inv hR rfl
    cases hR.consistent hc (.ty .pi) (.ty .sum)
  | box =>
    obtain ⟨_, _, _, _, hc⟩ := h.box_inv hR rfl
    cases hR.consistent hc (.ty .boxTy) (.ty .sum)
  | inj₁ => exact ⟨_, .inl rfl⟩
  | inj₂ => exact ⟨_, .inr rfl⟩
  | pair =>
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := h.pair_inv hR rfl
    cases hR.consistent hc (.ty .sigma) (.ty .sum)

theorem Typing.canonical_sigma {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)}
    (h : Typing R Δ γ v (.sigma q A B)) (hv : Value v) : ∃ a b, v = .pair a b := by
  cases hv with
  | ty ht => cases hR.consistent (h.isType_inv hR ht) (.ty .type) (.ty .sigma)
  | unit => cases hR.consistent (h.unit_inv hR rfl).2 (.ty .unitTy) (.ty .sigma)
  | lam =>
    obtain ⟨_, _, _, _, _, _, hc⟩ := h.lam_inv hR rfl
    cases hR.consistent hc (.ty .pi) (.ty .sigma)
  | box =>
    obtain ⟨_, _, _, _, hc⟩ := h.box_inv hR rfl
    cases hR.consistent hc (.ty .boxTy) (.ty .sigma)
  | inj₁ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₁_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .sigma)
  | inj₂ =>
    obtain ⟨_, _, _, _, _, hc⟩ := h.inj₂_inv hR rfl
    cases hR.consistent hc (.ty .sum) (.ty .sigma)
  | pair => exact ⟨_, _, rfl⟩

end Canonical

/-- Progress in a scope with no variables. -/
theorem Typing.progress_of_empty {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {a A : Tm Q n}
    (h : Typing R Δ γ a A) : (Fin n → False) → Value a ∨ ∃ a', Step a a' := by
  induction h with
  | sub _ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | var _ _ => intro hn; exact (hn 0).elim
  | weak _ _ _ _ => intro hn; exact (hn 0).elim
  | type => exact fun _ => .inl (.ty .type)
  | unitTy => exact fun _ => .inl (.ty .unitTy)
  | unit => exact fun _ => .inl .unit
  | pi _ _ _ _ => exact fun _ => .inl (.ty .pi)
  | lam _ _ _ _ => exact fun _ => .inl .lam
  | boxTy _ _ => exact fun _ => .inl (.ty .boxTy)
  | box _ _ => exact fun _ => .inl .box
  | sum _ _ _ _ => exact fun _ => .inl (.ty .sum)
  | inj₁ _ _ _ _ => exact fun _ => .inl .inj₁
  | inj₂ _ _ _ _ => exact fun _ => .inl .inj₂
  | sigma _ _ _ _ => exact fun _ => .inl (.ty .sigma)
  | pair _ _ _ _ _ _ => exact fun _ => .inl .pair
  | app ha _ ih _ =>
    intro hn
    rcases ih hn with hv | ⟨_, hs⟩
    · obtain ⟨_, _, _, rfl⟩ := ha.canonical_pi hR hv
      exact .inr ⟨_, .beta⟩
    · exact .inr ⟨_, .appCong hs⟩
  | letUnit ha _ _ ih _ _ =>
    intro hn
    rcases ih hn with hv | ⟨_, hs⟩
    · obtain rfl := ha.canonical_unitTy hR hv
      exact .inr ⟨_, .unitBeta⟩
    · exact .inr ⟨_, .unitCong hs⟩
  | letBox ha _ _ ih _ _ =>
    intro hn
    rcases ih hn with hv | ⟨_, hs⟩
    · obtain ⟨_, _, rfl⟩ := ha.canonical_boxTy hR hv
      exact .inr ⟨_, .boxBeta⟩
    · exact .inr ⟨_, .boxCong hs⟩
  | case _ ha _ _ _ ih _ _ _ =>
    intro hn
    rcases ih hn with hv | ⟨_, hs⟩
    · obtain ⟨_, rfl | rfl⟩ := ha.canonical_sum hR hv
      · exact .inr ⟨_, .case₁Beta⟩
      · exact .inr ⟨_, .case₂Beta⟩
    · exact .inr ⟨_, .caseCong hs⟩
  | spread ha _ _ ih _ _ =>
    intro hn
    rcases ih hn with hv | ⟨_, hs⟩
    · obtain ⟨_, _, rfl⟩ := ha.canonical_sigma hR hv
      exact .inr ⟨_, .spreadBeta⟩
    · exact .inr ⟨_, .spreadCong hs⟩

/-- Lemma 7.5: a closed typed term is a value or steps. -/
theorem Typing.progress {γ : GVec Q 0} {a A : Tm Q 0} (h : Typing R .nil γ a A) :
    Value a ∨ ∃ a', Step a a' :=
  h.progress_of_empty hR Fin.elim0

end Gradc
