import Gradc.Beta
import Gradc.Meta.Par
import Gradc.Meta.Preservation
import Gradc.Meta.Progress

/-!
# β-conversion has the laws stage 1 assumes

`Beta.convLaws : ConvLaws Beta`. The closure laws are inductions over the
definition. Injectivity of the type constructors and consistency come from
the Church–Rosser property (`Beta.join`): convertible terms have a common
`Pars`-reduct, and `Pars` keeps the head of a type former or a value, with
its grade.

With that, stage 1's theorems hold of the type system whose T-conv is
β-conversion, with no hypothesis left: `Typing.beta_preservation`,
`Typing.beta_progress`, and the rest by applying them to `Beta.convLaws`.
-/

namespace Gradc

variable {Q : Type}

/-! ## Closure under substitution -/

namespace Beta

theorem subst {m : Nat} {a b : Tm Q m} (h : Beta a b) :
    ∀ {n : Nat} (σ : Subst Q m n), Beta (a.subst σ) (b.subst σ) := by
  induction h with
  | refl a => intro _ σ; exact .refl _
  | symm _ ih => intro _ σ; exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => intro _ σ; exact .trans (ih₁ σ) (ih₂ σ)
  | beta => intro _ σ; rw [Tm.subst_inst]; exact .beta
  | unitBeta => intro _ σ; exact .unitBeta
  | boxBeta => intro _ σ; rw [Tm.subst_inst]; exact .boxBeta
  | case₁Beta => intro _ σ; exact .case₁Beta
  | case₂Beta => intro _ σ; exact .case₂Beta
  | spreadBeta =>
    intro _ σ
    simp only [Tm.subst, Tm.subst_inst]
    exact .spreadBeta
  | letUnit _ _ _ iha ihb ihM => intro _ σ; exact .letUnit (iha σ) (ihb σ) (ihM σ)
  | pi _ _ ihA ihB => intro _ σ; exact .pi (ihA σ) (ihB σ.up)
  | lam _ _ ihA iha => intro _ σ; exact .lam (ihA σ) (iha σ.up)
  | app _ _ iha ihb => intro _ σ; exact .app (iha σ) (ihb σ)
  | boxTy _ ihA => intro _ σ; exact .boxTy (ihA σ)
  | box _ iha => intro _ σ; exact .box (iha σ)
  | letBox _ _ _ iha ihb ihM => intro _ σ; exact .letBox (iha σ) (ihb σ.up) (ihM σ)
  | sum _ _ ih₁ ih₂ => intro _ σ; exact .sum (ih₁ σ) (ih₂ σ)
  | inj₁ _ iha => intro _ σ; exact .inj₁ (iha σ)
  | inj₂ _ iha => intro _ σ; exact .inj₂ (iha σ)
  | case _ _ _ _ iha ih₁ ih₂ ihM => intro _ σ; exact .case (iha σ) (ih₁ σ) (ih₂ σ) (ihM σ)
  | sigma _ _ ihA ihB => intro _ σ; exact .sigma (ihA σ) (ihB σ.up)
  | pair _ _ iha ihb => intro _ σ; exact .pair (iha σ) (ihb σ)
  | spread _ _ _ iha ihb ihM => intro _ σ; exact .spread (iha σ) (ihb σ.up) (ihM σ)

/-- Pointwise conversion of substitutions goes under a binder. -/
theorem up {m n : Nat} {σ τ : Subst Q m n} (h : ∀ i, Beta (σ i) (τ i)) :
    ∀ i, Beta (σ.up i) (τ.up i)
  | ⟨0, _⟩ => .refl _
  | ⟨i + 1, hi⟩ => by
    show Beta ((σ ⟨i, _⟩).rename Fin.succ) ((τ ⟨i, _⟩).rename Fin.succ)
    simpa only [Tm.rename_eq_subst] using (h ⟨i, Nat.lt_of_succ_lt_succ hi⟩).subst _

theorem subst_arg {m : Nat} (a : Tm Q m) :
    ∀ {n : Nat} {σ τ : Subst Q m n}, (∀ i, Beta (σ i) (τ i)) →
      Beta (a.subst σ) (a.subst τ) := by
  induction a with
  | var i => intro _ σ τ h; exact h i
  | type => intro _ σ τ h; exact .refl _
  | unitTy => intro _ σ τ h; exact .refl _
  | unit => intro _ σ τ h; exact .refl _
  | letUnit a b M iha ihb ihM => intro _ σ τ h; exact .letUnit (iha h) (ihb h) (ihM h)
  | pi q A B ihA ihB => intro _ σ τ h; exact .pi (ihA h) (ihB (up h))
  | lam q A a ihA iha => intro _ σ τ h; exact .lam (ihA h) (iha (up h))
  | app a b iha ihb => intro _ σ τ h; exact .app (iha h) (ihb h)
  | boxTy q A ihA => intro _ σ τ h; exact .boxTy (ihA h)
  | box q a iha => intro _ σ τ h; exact .box (iha h)
  | letBox a b M iha ihb ihM => intro _ σ τ h; exact .letBox (iha h) (ihb (up h)) (ihM h)
  | sum A₁ A₂ ih₁ ih₂ => intro _ σ τ h; exact .sum (ih₁ h) (ih₂ h)
  | inj₁ a iha => intro _ σ τ h; exact .inj₁ (iha h)
  | inj₂ a iha => intro _ σ τ h; exact .inj₂ (iha h)
  | case q a b₁ b₂ M iha ih₁ ih₂ ihM =>
    intro _ σ τ h; exact .case (iha h) (ih₁ h) (ih₂ h) (ihM h)
  | sigma q A B ihA ihB => intro _ σ τ h; exact .sigma (ihA h) (ihB (up h))
  | pair a b iha ihb => intro _ σ τ h; exact .pair (iha h) (ihb h)
  | spread a b M iha ihb ihM => intro _ σ τ h; exact .spread (iha h) (ihb (up h)) (ihM h)

/-- A step is a conversion. -/
theorem of_step {n : Nat} {a a' : Tm Q n} (h : Step a a') : Beta a a' := by
  induction h with
  | appCong _ ih => exact .app ih (.refl _)
  | beta => exact .beta
  | unitCong _ ih => exact .letUnit ih (.refl _) (.refl _)
  | unitBeta => exact .unitBeta
  | boxCong _ ih => exact .letBox ih (.refl _) (.refl _)
  | boxBeta => exact .boxBeta
  | caseCong _ ih => exact .case ih (.refl _) (.refl _) (.refl _)
  | case₁Beta => exact .case₁Beta
  | case₂Beta => exact .case₂Beta
  | spreadCong _ ih => exact .spread ih (.refl _) (.refl _)
  | spreadBeta => exact .spreadBeta

end Beta

/-! ## Parallel reduction is included in conversion -/

theorem Par.beta_conv {n : Nat} {a b : Tm Q n} (h : Par a b) : Beta a b := by
  induction h with
  | var i => exact .refl _
  | type => exact .refl _
  | unitTy => exact .refl _
  | unit => exact .refl _
  | letUnit _ _ _ iha ihb ihM => exact .letUnit iha ihb ihM
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ ihA iha => exact .lam ihA iha
  | app _ _ iha ihb => exact .app iha ihb
  | boxTy _ ihA => exact .boxTy ihA
  | box _ iha => exact .box iha
  | letBox _ _ _ iha ihb ihM => exact .letBox iha ihb ihM
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | inj₁ _ iha => exact .inj₁ iha
  | inj₂ _ iha => exact .inj₂ iha
  | case _ _ _ _ iha ih₁ ih₂ ihM => exact .case iha ih₁ ih₂ ihM
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | pair _ _ iha ihb => exact .pair iha ihb
  | spread _ _ _ iha ihb ihM => exact .spread iha ihb ihM
  | beta _ _ iha ihb => exact .trans (.app (.lam (.refl _) iha) ihb) .beta
  | unitBeta _ ihb => exact .trans .unitBeta ihb
  | boxBeta _ _ iha ihb => exact .trans (.letBox (.box iha) ihb (.refl _)) .boxBeta
  | case₁Beta _ _ iha ihb =>
    exact .trans (.case (.inj₁ iha) ihb (.refl _) (.refl _)) .case₁Beta
  | case₂Beta _ _ iha ihb =>
    exact .trans (.case (.inj₂ iha) (.refl _) ihb (.refl _)) .case₂Beta
  | spreadBeta _ _ _ ih₀ ih₁ ihb =>
    exact .trans (.spread (.pair ih₀ ih₁) ihb (.refl _)) .spreadBeta

theorem Pars.beta_conv {n : Nat} {a b : Tm Q n} (h : Pars a b) : Beta a b := by
  induction h with
  | refl a => exact .refl a
  | step h _ ih => exact .trans h.beta_conv ih

/-! ## `Pars` is closed under the term formers -/

namespace Pars

theorem letUnit {n : Nat} {a a' b b' M M' : Tm Q n} (ha : Pars a a') (hb : Pars b b')
    (hM : Pars M M') : Pars (.letUnit a b M) (.letUnit a' b' M') :=
  ((ha.map (f := fun x => .letUnit x b M) fun h => .letUnit h (.refl _) (.refl _)).trans
    (hb.map (f := fun x => .letUnit a' x M) fun h => .letUnit (.refl _) h (.refl _))).trans
    (hM.map (f := fun x => .letUnit a' b' x) fun h => .letUnit (.refl _) (.refl _) h)

theorem pi {n : Nat} {q : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} (hA : Pars A A')
    (hB : Pars B B') : Pars (.pi q A B) (.pi q A' B') :=
  (hA.map (f := fun x => .pi q x B) fun h => .pi h (.refl _)).trans
    (hB.map (f := fun x => .pi q A' x) fun h => .pi (.refl _) h)

theorem lam {n : Nat} {q : Q} {A A' : Tm Q n} {a a' : Tm Q (n + 1)} (hA : Pars A A')
    (ha : Pars a a') : Pars (.lam q A a) (.lam q A' a') :=
  (hA.map (f := fun x => .lam q x a) fun h => .lam h (.refl _)).trans
    (ha.map (f := fun x => .lam q A' x) fun h => .lam (.refl _) h)

theorem app {n : Nat} {a a' b b' : Tm Q n} (ha : Pars a a') (hb : Pars b b') :
    Pars (.app a b) (.app a' b') :=
  (ha.map (f := fun x => .app x b) fun h => .app h (.refl _)).trans
    (hb.map (f := fun x => .app a' x) fun h => .app (.refl _) h)

theorem boxTy {n : Nat} {q : Q} {A A' : Tm Q n} (hA : Pars A A') :
    Pars (.boxTy q A) (.boxTy q A') :=
  hA.map (f := fun x => .boxTy q x) fun h => .boxTy h

theorem box {n : Nat} {q : Q} {a a' : Tm Q n} (ha : Pars a a') : Pars (.box q a) (.box q a') :=
  ha.map (f := fun x => .box q x) fun h => .box h

theorem letBox {n : Nat} {a a' M M' : Tm Q n} {b b' : Tm Q (n + 1)} (ha : Pars a a')
    (hb : Pars b b') (hM : Pars M M') : Pars (.letBox a b M) (.letBox a' b' M') :=
  ((ha.map (f := fun x => .letBox x b M) fun h => .letBox h (.refl _) (.refl _)).trans
    (hb.map (f := fun x => .letBox a' x M) fun h => .letBox (.refl _) h (.refl _))).trans
    (hM.map (f := fun x => .letBox a' b' x) fun h => .letBox (.refl _) (.refl _) h)

theorem sum {n : Nat} {A₁ A₁' A₂ A₂' : Tm Q n} (h₁ : Pars A₁ A₁') (h₂ : Pars A₂ A₂') :
    Pars (.sum A₁ A₂) (.sum A₁' A₂') :=
  (h₁.map (f := fun x => .sum x A₂) fun h => .sum h (.refl _)).trans
    (h₂.map (f := fun x => .sum A₁' x) fun h => .sum (.refl _) h)

theorem inj₁ {n : Nat} {a a' : Tm Q n} (ha : Pars a a') : Pars (.inj₁ a) (.inj₁ a') :=
  ha.map (f := fun x => .inj₁ x) fun h => .inj₁ h

theorem inj₂ {n : Nat} {a a' : Tm Q n} (ha : Pars a a') : Pars (.inj₂ a) (.inj₂ a') :=
  ha.map (f := fun x => .inj₂ x) fun h => .inj₂ h

theorem case {n : Nat} {q : Q} {a a' b₁ b₁' b₂ b₂' M M' : Tm Q n} (ha : Pars a a')
    (h₁ : Pars b₁ b₁') (h₂ : Pars b₂ b₂') (hM : Pars M M') :
    Pars (.case q a b₁ b₂ M) (.case q a' b₁' b₂' M') :=
  (((ha.map (f := fun x => .case q x b₁ b₂ M) fun h =>
        .case h (.refl _) (.refl _) (.refl _)).trans
      (h₁.map (f := fun x => .case q a' x b₂ M) fun h =>
        .case (.refl _) h (.refl _) (.refl _))).trans
      (h₂.map (f := fun x => .case q a' b₁' x M) fun h =>
        .case (.refl _) (.refl _) h (.refl _))).trans
    (hM.map (f := fun x => .case q a' b₁' b₂' x) fun h =>
      .case (.refl _) (.refl _) (.refl _) h)

theorem sigma {n : Nat} {q : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} (hA : Pars A A')
    (hB : Pars B B') : Pars (.sigma q A B) (.sigma q A' B') :=
  (hA.map (f := fun x => .sigma q x B) fun h => .sigma h (.refl _)).trans
    (hB.map (f := fun x => .sigma q A' x) fun h => .sigma (.refl _) h)

theorem pair {n : Nat} {a a' b b' : Tm Q n} (ha : Pars a a') (hb : Pars b b') :
    Pars (.pair a b) (.pair a' b') :=
  (ha.map (f := fun x => .pair x b) fun h => .pair h (.refl _)).trans
    (hb.map (f := fun x => .pair a' x) fun h => .pair (.refl _) h)

theorem spread {n : Nat} {a a' M M' : Tm Q n} {b b' : Tm Q (n + 1)} (ha : Pars a a')
    (hb : Pars b b') (hM : Pars M M') : Pars (.spread a b M) (.spread a' b' M') :=
  ((ha.map (f := fun x => .spread x b M) fun h => .spread h (.refl _) (.refl _)).trans
    (hb.map (f := fun x => .spread a' x M) fun h => .spread (.refl _) h (.refl _))).trans
    (hM.map (f := fun x => .spread a' b' x) fun h => .spread (.refl _) (.refl _) h)

end Pars

/-! ## Church–Rosser -/

/-- Convertible terms have a common reduct. -/
theorem Beta.join {n : Nat} {a b : Tm Q n} (h : Beta a b) : ∃ c, Pars a c ∧ Pars b c := by
  induction h with
  | refl a => exact ⟨a, .refl a, .refl a⟩
  | symm _ ih => obtain ⟨c, h₁, h₂⟩ := ih; exact ⟨c, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c, hac, hbc⟩ := ih₁
    obtain ⟨d, hbd, hcd⟩ := ih₂
    obtain ⟨e, hce, hde⟩ := hbc.confluence hbd
    exact ⟨e, hac.trans hce, hcd.trans hde⟩
  | beta => exact ⟨_, .single (.beta (.refl _) (.refl _)), .refl _⟩
  | unitBeta => exact ⟨_, .single (.unitBeta (.refl _)), .refl _⟩
  | boxBeta => exact ⟨_, .single (.boxBeta (.refl _) (.refl _)), .refl _⟩
  | case₁Beta => exact ⟨_, .single (.case₁Beta (.refl _) (.refl _)), .refl _⟩
  | case₂Beta => exact ⟨_, .single (.case₂Beta (.refl _) (.refl _)), .refl _⟩
  | spreadBeta => exact ⟨_, .single (.spreadBeta (.refl _) (.refl _) (.refl _)), .refl _⟩
  | letUnit _ _ _ iha ihb ihM =>
    obtain ⟨_, ha, ha'⟩ := iha; obtain ⟨_, hb, hb'⟩ := ihb; obtain ⟨_, hM, hM'⟩ := ihM
    exact ⟨_, .letUnit ha hb hM, .letUnit ha' hb' hM'⟩
  | pi _ _ ihA ihB =>
    obtain ⟨_, hA, hA'⟩ := ihA; obtain ⟨_, hB, hB'⟩ := ihB
    exact ⟨_, .pi hA hB, .pi hA' hB'⟩
  | lam _ _ ihA iha =>
    obtain ⟨_, hA, hA'⟩ := ihA; obtain ⟨_, ha, ha'⟩ := iha
    exact ⟨_, .lam hA ha, .lam hA' ha'⟩
  | app _ _ iha ihb =>
    obtain ⟨_, ha, ha'⟩ := iha; obtain ⟨_, hb, hb'⟩ := ihb
    exact ⟨_, .app ha hb, .app ha' hb'⟩
  | boxTy _ ihA => obtain ⟨_, hA, hA'⟩ := ihA; exact ⟨_, .boxTy hA, .boxTy hA'⟩
  | box _ iha => obtain ⟨_, ha, ha'⟩ := iha; exact ⟨_, .box ha, .box ha'⟩
  | letBox _ _ _ iha ihb ihM =>
    obtain ⟨_, ha, ha'⟩ := iha; obtain ⟨_, hb, hb'⟩ := ihb; obtain ⟨_, hM, hM'⟩ := ihM
    exact ⟨_, .letBox ha hb hM, .letBox ha' hb' hM'⟩
  | sum _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁, h₁'⟩ := ih₁; obtain ⟨_, h₂, h₂'⟩ := ih₂
    exact ⟨_, .sum h₁ h₂, .sum h₁' h₂'⟩
  | inj₁ _ iha => obtain ⟨_, ha, ha'⟩ := iha; exact ⟨_, .inj₁ ha, .inj₁ ha'⟩
  | inj₂ _ iha => obtain ⟨_, ha, ha'⟩ := iha; exact ⟨_, .inj₂ ha, .inj₂ ha'⟩
  | case _ _ _ _ iha ih₁ ih₂ ihM =>
    obtain ⟨_, ha, ha'⟩ := iha; obtain ⟨_, h₁, h₁'⟩ := ih₁
    obtain ⟨_, h₂, h₂'⟩ := ih₂; obtain ⟨_, hM, hM'⟩ := ihM
    exact ⟨_, .case ha h₁ h₂ hM, .case ha' h₁' h₂' hM'⟩
  | sigma _ _ ihA ihB =>
    obtain ⟨_, hA, hA'⟩ := ihA; obtain ⟨_, hB, hB'⟩ := ihB
    exact ⟨_, .sigma hA hB, .sigma hA' hB'⟩
  | pair _ _ iha ihb =>
    obtain ⟨_, ha, ha'⟩ := iha; obtain ⟨_, hb, hb'⟩ := ihb
    exact ⟨_, .pair ha hb, .pair ha' hb'⟩
  | spread _ _ _ iha ihb ihM =>
    obtain ⟨_, ha, ha'⟩ := iha; obtain ⟨_, hb, hb'⟩ := ihb; obtain ⟨_, hM, hM'⟩ := ihM
    exact ⟨_, .spread ha hb hM, .spread ha' hb' hM'⟩

/-- β-conversion is joinability under parallel reduction. -/
theorem Beta.iff_join {n : Nat} {a b : Tm Q n} : Beta a b ↔ ∃ c, Pars a c ∧ Pars b c :=
  ⟨Beta.join, fun ⟨_, ha, hb⟩ => .trans ha.beta_conv (.symm hb.beta_conv)⟩

/-! ## Reducts of type formers and of values -/

theorem Pars.pi_inv {n : Nat} {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)} {c : Tm Q n}
    (h : Pars (.pi q A B) c) : ∃ A' B', c = .pi q A' B' ∧ Pars A A' ∧ Pars B B' := by
  generalize hx : Tm.pi q A B = x at h
  induction h generalizing A B with
  | refl => subst hx; exact ⟨A, B, rfl, .refl A, .refl B⟩
  | step hp _ ih =>
    subst hx
    cases hp with
    | pi hA hB =>
      obtain ⟨A', B', rfl, hA', hB'⟩ := ih rfl
      exact ⟨A', B', rfl, .step hA hA', .step hB hB'⟩

theorem Pars.sigma_inv {n : Nat} {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)} {c : Tm Q n}
    (h : Pars (.sigma q A B) c) : ∃ A' B', c = .sigma q A' B' ∧ Pars A A' ∧ Pars B B' := by
  generalize hx : Tm.sigma q A B = x at h
  induction h generalizing A B with
  | refl => subst hx; exact ⟨A, B, rfl, .refl A, .refl B⟩
  | step hp _ ih =>
    subst hx
    cases hp with
    | sigma hA hB =>
      obtain ⟨A', B', rfl, hA', hB'⟩ := ih rfl
      exact ⟨A', B', rfl, .step hA hA', .step hB hB'⟩

theorem Pars.boxTy_inv {n : Nat} {q : Q} {A c : Tm Q n} (h : Pars (.boxTy q A) c) :
    ∃ A', c = .boxTy q A' ∧ Pars A A' := by
  generalize hx : Tm.boxTy q A = x at h
  induction h generalizing A with
  | refl => subst hx; exact ⟨A, rfl, .refl A⟩
  | step hp _ ih =>
    subst hx
    cases hp with
    | boxTy hA =>
      obtain ⟨A', rfl, hA'⟩ := ih rfl
      exact ⟨A', rfl, .step hA hA'⟩

theorem Pars.sum_inv {n : Nat} {A₁ A₂ c : Tm Q n} (h : Pars (.sum A₁ A₂) c) :
    ∃ A₁' A₂', c = .sum A₁' A₂' ∧ Pars A₁ A₁' ∧ Pars A₂ A₂' := by
  generalize hx : Tm.sum A₁ A₂ = x at h
  induction h generalizing A₁ A₂ with
  | refl => subst hx; exact ⟨A₁, A₂, rfl, .refl A₁, .refl A₂⟩
  | step hp _ ih =>
    subst hx
    cases hp with
    | sum h₁ h₂ =>
      obtain ⟨A₁', A₂', rfl, h₁', h₂'⟩ := ih rfl
      exact ⟨A₁', A₂', rfl, .step h₁ h₁', .step h₂ h₂'⟩

namespace Consistent

theorem of_value {n : Nat} {a : Tm Q n} (hv : Value a) : Consistent a a := by
  cases hv with
  | ty ht => cases ht <;> constructor
  | _ => constructor

theorem symm {n : Nat} {a b : Tm Q n} (h : Consistent a b) : Consistent b a := by
  cases h <;> constructor

theorem trans {n : Nat} {a b c : Tm Q n} (h₁ : Consistent a b) (h₂ : Consistent b c) :
    Consistent a c := by
  cases h₁ <;> cases h₂ <;> constructor

end Consistent

/-- A parallel step of a value gives a value with the same head. -/
theorem Par.value {n : Nat} {a b : Tm Q n} (h : Par a b) (hv : Value a) :
    Value b ∧ Consistent a b := by
  cases hv with
  | ty ht => cases ht <;> cases h <;> exact ⟨.ty (by constructor), by constructor⟩
  | unit => cases h; exact ⟨.unit, .unit⟩
  | lam => cases h; exact ⟨.lam, .lam⟩
  | box => cases h; exact ⟨.box, .box⟩
  | inj₁ => cases h; exact ⟨.inj₁, .inj₁⟩
  | inj₂ => cases h; exact ⟨.inj₂, .inj₂⟩
  | pair => cases h; exact ⟨.pair, .pair⟩

theorem Pars.value {n : Nat} {a b : Tm Q n} (h : Pars a b) (hv : Value a) : Consistent a b := by
  induction h with
  | refl => exact .of_value hv
  | step hp _ ih => exact (hp.value hv).2.trans (ih (hp.value hv).1)

/-! ## The laws -/

theorem Beta.convLaws : ConvLaws (@Beta Q) where
  refl := .refl
  symm := .symm
  trans := .trans
  step := Beta.of_step
  subst σ h := h.subst σ
  subst_arg A _ _ h := Beta.subst_arg A h
  pi_inj h := by
    obtain ⟨c, h₁, h₂⟩ := h.join
    obtain ⟨A₁, B₁, rfl, hA₁, hB₁⟩ := h₁.pi_inv
    obtain ⟨A₂, B₂, hc, hA₂, hB₂⟩ := h₂.pi_inv
    cases hc
    exact ⟨rfl, .trans hA₁.beta_conv (.symm hA₂.beta_conv),
      .trans hB₁.beta_conv (.symm hB₂.beta_conv)⟩
  sigma_inj h := by
    obtain ⟨c, h₁, h₂⟩ := h.join
    obtain ⟨A₁, B₁, rfl, hA₁, hB₁⟩ := h₁.sigma_inv
    obtain ⟨A₂, B₂, hc, hA₂, hB₂⟩ := h₂.sigma_inv
    cases hc
    exact ⟨rfl, .trans hA₁.beta_conv (.symm hA₂.beta_conv),
      .trans hB₁.beta_conv (.symm hB₂.beta_conv)⟩
  boxTy_inj h := by
    obtain ⟨c, h₁, h₂⟩ := h.join
    obtain ⟨A₁, rfl, hA₁⟩ := h₁.boxTy_inv
    obtain ⟨A₂, hc, hA₂⟩ := h₂.boxTy_inv
    cases hc
    exact ⟨rfl, .trans hA₁.beta_conv (.symm hA₂.beta_conv)⟩
  sum_inj h := by
    obtain ⟨c, h₁, h₂⟩ := h.join
    obtain ⟨A₁, B₁, rfl, hA₁, hB₁⟩ := h₁.sum_inv
    obtain ⟨A₂, B₂, hc, hA₂, hB₂⟩ := h₂.sum_inv
    cases hc
    exact ⟨.trans hA₁.beta_conv (.symm hA₂.beta_conv),
      .trans hB₁.beta_conv (.symm hB₂.beta_conv)⟩
  consistent h hA hB := by
    obtain ⟨c, h₁, h₂⟩ := h.join
    exact (h₁.value hA).trans (h₂.value hB).symm

/-! ## Stage 1's theorems, for β-conversion -/

section

variable [POSemiring Q]

/-- Preservation for GraD with β-conversion in T-conv. -/
theorem Typing.beta_preservation {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {a a' A : Tm Q n}
    (h : Typing (@Beta Q) Δ γ a A) (hs : Step a a') : Typing (@Beta Q) Δ γ a' A :=
  h.preservation Beta.convLaws hs

/-- Progress for GraD with β-conversion in T-conv. -/
theorem Typing.beta_progress {γ : GVec Q 0} {a A : Tm Q 0}
    (h : Typing (@Beta Q) .nil γ a A) : Value a ∨ ∃ a', Step a a' :=
  h.progress Beta.convLaws

/-- Regularity for GraD with β-conversion in T-conv. -/
theorem Typing.beta_regularity {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {a A : Tm Q n}
    (h : Typing (@Beta Q) Δ γ a A) : ∃ γ', Typing (@Beta Q) Δ γ' A .type :=
  h.regularity Beta.convLaws

end

end Gradc
