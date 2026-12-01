import Gradc.Meta.Basic

/-!
# Weakening and substitution

`SubR R Γ Γ' σ g` says that `σ` takes terms over `Γ` to terms over `Γ'`, and
`g` takes their grade vectors along. It is built from three steps: `wk`
inserts a new innermost variable, `here` replaces the innermost variable by a
term of its type, and `there` goes under a binder. One induction on typing
(`Typing.substR`) then gives both the artifact's Lemma 7.3, weakening at any
depth, and its Lemma 7.2, substitution at any depth.
-/

namespace Gradc

variable {Q : Type} [POSemiring Q]

open POSemiring

inductive SubR (R : Conv Q) :
    {m n : Nat} → Ctx Q m → Ctx Q n → Subst Q m n → (GVec Q m → GVec Q n) → Prop where
  /-- Insert a new innermost variable of type `B`, used zero times. -/
  | wk {n : Nat} {Δ : Ctx Q n} {B : Tm Q n} {γB : GVec Q n} :
      Typing R Δ γB B .type →
      SubR R Δ (.snoc Δ B) (fun i => .var i.succ) (GVec.cons 0)
  /-- Replace the innermost variable by `a`; each use of it costs `δ`. -/
  | here {n : Nat} {Δ : Ctx Q n} {A a : Tm Q n} {δ : GVec Q n} :
      Typing R Δ δ a A →
      SubR R (.snoc Δ A) Δ (scons a Subst.ids) (fun γ => γ.tail + γ 0 * δ)
  /-- Go under a binder of type `A`. -/
  | there {m n : Nat} {Γ : Ctx Q m} {Γ' : Ctx Q n} {σ : Subst Q m n}
      {g : GVec Q m → GVec Q n} (A : Tm Q m) :
      SubR R Γ Γ' σ g →
      SubR R (.snoc Γ A) (.snoc Γ' (A.subst σ)) (Subst.up σ)
        (fun γ => GVec.cons (γ 0) (g γ.tail))

namespace SubR

variable {R : Conv Q} {m n : Nat} {Γ : Ctx Q m} {Γ' : Ctx Q n} {σ : Subst Q m n}
  {g : GVec Q m → GVec Q n}

theorem add (h : SubR R Γ Γ' σ g) (γ δ : GVec Q m) : g (γ + δ) = g γ + g δ := by
  induction h with
  | wk _ => simp
  | here _ =>
    simp only [GVec.tail_add, GVec.add_head, GVec.add_smul]
    exact GVec.add_add_add_comm _ _ _ _
  | there _ _ ih => simp [ih]

theorem smul (h : SubR R Γ Γ' σ g) (q : Q) (γ : GVec Q m) : g (q * γ) = q * g γ := by
  induction h with
  | wk _ => simp
  | here _ =>
    simp only [GVec.tail_smul, GVec.smul_head, GVec.mul_smul, GVec.smul_add]
  | there _ _ ih => simp [ih]

theorem mono (h : SubR R Γ Γ' σ g) {γ δ : GVec Q m} (hle : γ ≤ δ) : g γ ≤ g δ := by
  induction h with
  | wk _ => exact GVec.cons_le_cons.mpr ⟨POSemiring.le_refl _, hle⟩
  | here _ =>
    exact GVec.add_le_add (GVec.tail_le hle)
      (fun i => POSemiring.mul_le_mul_right _ _ _ (hle 0))
  | there _ _ ih => exact GVec.cons_le_cons.mpr ⟨hle 0, ih (GVec.tail_le hle)⟩

end SubR

open Tm in
/-- Typing is closed under well-typed substitutions, which include
weakenings. -/
theorem Typing.substR {R : Conv Q}
    (hR : ∀ {m n : Nat} {A B : Tm Q m} (σ : Subst Q m n), R A B → R (A.subst σ) (B.subst σ))
    {m : Nat} {Γ : Ctx Q m} {γ : GVec Q m} {a A : Tm Q m} (h : Typing R Γ γ a A) :
    ∀ {n : Nat} {Γ' : Ctx Q n} {σ : Subst Q m n} {g : GVec Q m → GVec Q n},
      SubR R Γ Γ' σ g → Typing R Γ' (g γ) (a.subst σ) (A.subst σ) := by
  induction h with
  | sub _ hle ih => intro _ _ _ _ hσ; exact .sub (ih hσ) (hσ.mono hle)
  | type => intro _ _ _ _ hσ; cases hσ with | wk hB => exact .weak .type hB
  | unitTy => intro _ _ _ _ hσ; cases hσ with | wk hB => exact .weak .unitTy hB
  | unit => intro _ _ _ _ hσ; cases hσ with | wk hB => exact .weak .unit hB
  | @var n Δ γ A hA ih =>
    intro _ _ _ _ hσ
    cases hσ with
    | wk hB =>
      simp only [subst_succ_eq_wk]
      exact .weak (.var hA) hB
    | @here _ _ _ a δ ha =>
      show Typing R _ (GVec.tail (GVec.cons 1 ((0 : Q) * γ)) + (1 : Q) * δ) a
        (A.wk.subst (scons a Subst.ids))
      simpa using ha
    | @there _ _ _ _ σ' g _ hσ' =>
      show Typing R _ (GVec.cons 1 (g ((0 : Q) * γ))) (.var 0) (A.wk.subst (Subst.up σ'))
      rw [hσ'.smul, ← wk_subst]
      exact .var (ih hσ')
  | @weak n Δ γ₁ γ₂ a A B ha hA iha ihA =>
    intro _ _ _ _ hσ
    cases hσ with
    | wk hC =>
      simp only [subst_succ_eq_wk]
      exact .weak (.weak ha hA) hC
    | @here _ _ _ c δ _ =>
      show Typing R _ (GVec.tail (GVec.cons 0 γ₁) + (0 : Q) * δ) (a.wk.subst (scons c Subst.ids))
        (B.wk.subst (scons c Subst.ids))
      simpa using ha
    | @there _ _ _ _ σ' g _ hσ' =>
      show Typing R _ (GVec.cons 0 (g γ₁)) (a.wk.subst (Subst.up σ')) (B.wk.subst (Subst.up σ'))
      rw [← wk_subst, ← wk_subst]
      exact .weak (iha hσ') (ihA hσ')
  | pi _ _ ihA ihB =>
    intro _ _ _ _ hσ
    rw [hσ.add]; exact .pi (ihA hσ) (ihB (hσ.there _))
  | lam _ _ iha ihA =>
    intro _ _ _ _ hσ
    exact .lam (iha (hσ.there _)) (ihA hσ)
  | app _ _ iha ihb =>
    intro _ _ _ _ hσ
    rw [hσ.add, hσ.smul, subst_inst]; exact .app (iha hσ) (ihb hσ)
  | conv _ _ hAB iha ihB =>
    intro _ _ _ _ hσ
    exact .conv (iha hσ) (ihB hσ) (hR _ hAB)
  | letUnit _ _ _ iha ihb ihB =>
    intro _ _ _ _ hσ
    have hb := ihb hσ
    rw [subst_inst] at hb
    rw [hσ.add, subst_inst]; exact .letUnit (iha hσ) hb (ihB (hσ.there _))
  | boxTy _ ih => intro _ _ _ _ hσ; exact .boxTy (ih hσ)
  | box _ ih => intro _ _ _ _ hσ; rw [hσ.smul]; exact .box (ih hσ)
  | letBox _ _ _ iha ihb ihB =>
    intro _ _ _ _ hσ
    have hb := ihb (hσ.there _)
    rw [subst_under_up] at hb
    rw [hσ.add, subst_inst]; exact .letBox (iha hσ) hb (ihB (hσ.there _))
  | sum _ _ ih₁ ih₂ =>
    intro _ _ _ _ hσ
    rw [hσ.add]; exact .sum (ih₁ hσ) (ih₂ hσ)
  | inj₁ _ _ iha ihA => intro _ _ _ _ hσ; exact .inj₁ (iha hσ) (ihA hσ)
  | inj₂ _ _ iha ihA => intro _ _ _ _ hσ; exact .inj₂ (iha hσ) (ihA hσ)
  | case hq _ _ _ _ iha ihb₁ ihb₂ ihB =>
    intro _ _ _ _ hσ
    have hb₁ := ihb₁ hσ
    have hb₂ := ihb₂ hσ
    rw [pi_under_subst] at hb₁ hb₂
    rw [hσ.add, hσ.smul, subst_inst]
    exact .case hq (iha hσ) hb₁ hb₂ (ihB (hσ.there _))
  | sigma _ _ ihA ihB =>
    intro _ _ _ _ hσ
    rw [hσ.add]; exact .sigma (ihA hσ) (ihB (hσ.there _))
  | pair _ _ _ iha ihb ihB =>
    intro _ _ _ _ hσ
    have hb := ihb hσ
    rw [subst_inst] at hb
    rw [hσ.add, hσ.smul]; exact .pair (iha hσ) hb (ihB (hσ.there _))
  | spread _ _ _ iha ihb ihB =>
    intro _ _ _ _ hσ
    have hb := ihb (hσ.there _)
    rw [pi_shift₂_subst] at hb
    rw [hσ.add, subst_inst]; exact .spread (iha hσ) hb (ihB (hσ.there _))

namespace ConvLaws

variable {R : Conv Q}

omit [POSemiring Q] in
theorem wk (hR : ConvLaws R) {n : Nat} {A B : Tm Q n} (h : R A B) : R A.wk B.wk := by
  have := hR.subst (fun i => .var i.succ) h; simpa using this

omit [POSemiring Q] in
/-- Conversion of the argument of an instantiation. -/
theorem inst_arg (hR : ConvLaws R) {n : Nat} (B : Tm Q (n + 1)) {a a' : Tm Q n} (h : R a a') :
    R (B.inst a) (B.inst a') :=
  hR.subst_arg B fun i => match i with
    | ⟨0, _⟩ => h
    | ⟨_ + 1, _⟩ => hR.refl _

end ConvLaws

variable {R : Conv Q}

/-- Substitution for the innermost variable: the artifact's Lemma 7.2 at
depth zero. -/
theorem Typing.inst (hR : ConvLaws R) {n : Nat} {Δ : Ctx Q n} {A a : Tm Q n}
    {b B : Tm Q (n + 1)} {q : Q} {γ δ : GVec Q n}
    (hb : Typing R (.snoc Δ A) (.cons q γ) b B) (ha : Typing R Δ δ a A) :
    Typing R Δ (γ + q * δ) (b.inst a) (B.inst a) := by
  have := hb.substR hR.subst (.here ha); simpa using this

/-- Weakening under one binder. -/
theorem Typing.weaken_under (hR : ConvLaws R) {n : Nat} {Δ : Ctx Q n} {A C : Tm Q n}
    {b B : Tm Q (n + 1)} {r : Q} {γ γC : GVec Q n}
    (hb : Typing R (.snoc Δ A) (.cons r γ) b B) (hC : Typing R Δ γC C .type) :
    Typing R (.snoc (.snoc Δ C) A.wk) (.cons r (.cons 0 γ))
      (b.rename (Ren.up Fin.succ)) (B.rename (Ren.up Fin.succ)) := by
  have := hb.substR hR.subst (SubR.there A (SubR.wk hC))
  simpa [Tm.rename_up_succ] using this

end Gradc
