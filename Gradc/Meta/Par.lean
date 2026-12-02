import Gradc.Step

/-!
# Parallel reduction and its confluence

`Par a b` contracts any number of the β-redexes present in `a` at once.
`Tm.dev a` contracts all of them, and every parallel reduct of `a` reduces to
it in one more parallel step (`Par.triangle`, Takahashi's method). So `Par`
has the diamond property and its reflexive-transitive closure `Pars` is
confluent. `Gradc/Meta/Beta.lean` uses this for the Church–Rosser property of
β-conversion.
-/

namespace Gradc

variable {Q : Type}

inductive Par : {n : Nat} → Tm Q n → Tm Q n → Prop where
  | var {n : Nat} (i : Fin n) : Par (.var i) (.var i)
  | type {n : Nat} : Par (n := n) .type .type
  | unitTy {n : Nat} : Par (n := n) .unitTy .unitTy
  | unit {n : Nat} : Par (n := n) .unit .unit
  | letUnit {n : Nat} {a a' b b' M M' : Tm Q n} :
      Par a a' → Par b b' → Par M M' → Par (.letUnit a b M) (.letUnit a' b' M')
  | pi {n : Nat} {q : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} :
      Par A A' → Par B B' → Par (.pi q A B) (.pi q A' B')
  | lam {n : Nat} {q : Q} {A A' : Tm Q n} {a a' : Tm Q (n + 1)} :
      Par A A' → Par a a' → Par (.lam q A a) (.lam q A' a')
  | app {n : Nat} {a a' b b' : Tm Q n} :
      Par a a' → Par b b' → Par (.app a b) (.app a' b')
  | boxTy {n : Nat} {q : Q} {A A' : Tm Q n} :
      Par A A' → Par (.boxTy q A) (.boxTy q A')
  | box {n : Nat} {q : Q} {a a' : Tm Q n} :
      Par a a' → Par (.box q a) (.box q a')
  | letBox {n : Nat} {a a' M M' : Tm Q n} {b b' : Tm Q (n + 1)} :
      Par a a' → Par b b' → Par M M' → Par (.letBox a b M) (.letBox a' b' M')
  | sum {n : Nat} {A₁ A₁' A₂ A₂' : Tm Q n} :
      Par A₁ A₁' → Par A₂ A₂' → Par (.sum A₁ A₂) (.sum A₁' A₂')
  | inj₁ {n : Nat} {a a' : Tm Q n} :
      Par a a' → Par (.inj₁ a) (.inj₁ a')
  | inj₂ {n : Nat} {a a' : Tm Q n} :
      Par a a' → Par (.inj₂ a) (.inj₂ a')
  | case {n : Nat} {q : Q} {a a' b₁ b₁' b₂ b₂' M M' : Tm Q n} :
      Par a a' → Par b₁ b₁' → Par b₂ b₂' → Par M M' →
      Par (.case q a b₁ b₂ M) (.case q a' b₁' b₂' M')
  | sigma {n : Nat} {q : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} :
      Par A A' → Par B B' → Par (.sigma q A B) (.sigma q A' B')
  | pair {n : Nat} {a a' b b' : Tm Q n} :
      Par a a' → Par b b' → Par (.pair a b) (.pair a' b')
  | spread {n : Nat} {a a' M M' : Tm Q n} {b b' : Tm Q (n + 1)} :
      Par a a' → Par b b' → Par M M' → Par (.spread a b M) (.spread a' b' M')
  | beta {n : Nat} {q : Q} {A : Tm Q n} {a a' : Tm Q (n + 1)} {b b' : Tm Q n} :
      Par a a' → Par b b' → Par (.app (.lam q A a) b) (a'.inst b')
  | unitBeta {n : Nat} {b b' M : Tm Q n} :
      Par b b' → Par (.letUnit .unit b M) b'
  | boxBeta {n : Nat} {q : Q} {a a' M : Tm Q n} {b b' : Tm Q (n + 1)} :
      Par a a' → Par b b' → Par (.letBox (.box q a) b M) (b'.inst a')
  | case₁Beta {n : Nat} {q : Q} {a a' b₁ b₁' b₂ M : Tm Q n} :
      Par a a' → Par b₁ b₁' → Par (.case q (.inj₁ a) b₁ b₂ M) (.app b₁' a')
  | case₂Beta {n : Nat} {q : Q} {a a' b₁ b₂ b₂' M : Tm Q n} :
      Par a a' → Par b₂ b₂' → Par (.case q (.inj₂ a) b₁ b₂ M) (.app b₂' a')
  | spreadBeta {n : Nat} {a₀ a₀' a₁ a₁' M : Tm Q n} {b b' : Tm Q (n + 1)} :
      Par a₀ a₀' → Par a₁ a₁' → Par b b' →
      Par (.spread (.pair a₀ a₁) b M) (.app (b'.inst a₀') a₁')

/-- The reflexive-transitive closure of `Par`. -/
inductive Pars : {n : Nat} → Tm Q n → Tm Q n → Prop where
  | refl {n : Nat} (a : Tm Q n) : Pars a a
  | step {n : Nat} {a b c : Tm Q n} : Par a b → Pars b c → Pars a c

/-- The complete development: contract every β-redex of the term. -/
def Tm.dev : {n : Nat} → Tm Q n → Tm Q n
  | _, .var i => .var i
  | _, .type => .type
  | _, .unitTy => .unitTy
  | _, .unit => .unit
  | _, .letUnit .unit b _ => dev b
  | _, .letUnit a b M => .letUnit (dev a) (dev b) (dev M)
  | _, .pi q A B => .pi q (dev A) (dev B)
  | _, .lam q A a => .lam q (dev A) (dev a)
  | _, .app (.lam _ _ a) b => (dev a).inst (dev b)
  | _, .app a b => .app (dev a) (dev b)
  | _, .boxTy q A => .boxTy q (dev A)
  | _, .box q a => .box q (dev a)
  | _, .letBox (.box _ a) b _ => (dev b).inst (dev a)
  | _, .letBox a b M => .letBox (dev a) (dev b) (dev M)
  | _, .sum A₁ A₂ => .sum (dev A₁) (dev A₂)
  | _, .inj₁ a => .inj₁ (dev a)
  | _, .inj₂ a => .inj₂ (dev a)
  | _, .case _ (.inj₁ a) b₁ _ _ => .app (dev b₁) (dev a)
  | _, .case _ (.inj₂ a) _ b₂ _ => .app (dev b₂) (dev a)
  | _, .case q a b₁ b₂ M => .case q (dev a) (dev b₁) (dev b₂) (dev M)
  | _, .sigma q A B => .sigma q (dev A) (dev B)
  | _, .pair a b => .pair (dev a) (dev b)
  | _, .spread (.pair a₀ a₁) b _ => .app ((dev b).inst (dev a₀)) (dev a₁)
  | _, .spread a b M => .spread (dev a) (dev b) (dev M)

namespace Par

theorem refl : ∀ {n : Nat} (a : Tm Q n), Par a a
  | _, .var i => .var i
  | _, .type => .type
  | _, .unitTy => .unitTy
  | _, .unit => .unit
  | _, .letUnit a b M => .letUnit (refl a) (refl b) (refl M)
  | _, .pi _ A B => .pi (refl A) (refl B)
  | _, .lam _ A a => .lam (refl A) (refl a)
  | _, .app a b => .app (refl a) (refl b)
  | _, .boxTy _ A => .boxTy (refl A)
  | _, .box _ a => .box (refl a)
  | _, .letBox a b M => .letBox (refl a) (refl b) (refl M)
  | _, .sum A₁ A₂ => .sum (refl A₁) (refl A₂)
  | _, .inj₁ a => .inj₁ (refl a)
  | _, .inj₂ a => .inj₂ (refl a)
  | _, .case _ a b₁ b₂ M => .case (refl a) (refl b₁) (refl b₂) (refl M)
  | _, .sigma _ A B => .sigma (refl A) (refl B)
  | _, .pair a b => .pair (refl a) (refl b)
  | _, .spread a b M => .spread (refl a) (refl b) (refl M)

theorem rename {m : Nat} {a b : Tm Q m} (h : Par a b) :
    ∀ {n : Nat} (ρ : Ren m n), Par (a.rename ρ) (b.rename ρ) := by
  induction h with
  | var i => intro _ ρ; exact .var _
  | type => intro _ ρ; exact .type
  | unitTy => intro _ ρ; exact .unitTy
  | unit => intro _ ρ; exact .unit
  | letUnit _ _ _ iha ihb ihM => intro _ ρ; exact .letUnit (iha ρ) (ihb ρ) (ihM ρ)
  | pi _ _ ihA ihB => intro _ ρ; exact .pi (ihA ρ) (ihB ρ.up)
  | lam _ _ ihA iha => intro _ ρ; exact .lam (ihA ρ) (iha ρ.up)
  | app _ _ iha ihb => intro _ ρ; exact .app (iha ρ) (ihb ρ)
  | boxTy _ ihA => intro _ ρ; exact .boxTy (ihA ρ)
  | box _ iha => intro _ ρ; exact .box (iha ρ)
  | letBox _ _ _ iha ihb ihM => intro _ ρ; exact .letBox (iha ρ) (ihb ρ.up) (ihM ρ)
  | sum _ _ ih₁ ih₂ => intro _ ρ; exact .sum (ih₁ ρ) (ih₂ ρ)
  | inj₁ _ iha => intro _ ρ; exact .inj₁ (iha ρ)
  | inj₂ _ iha => intro _ ρ; exact .inj₂ (iha ρ)
  | case _ _ _ _ iha ih₁ ih₂ ihM => intro _ ρ; exact .case (iha ρ) (ih₁ ρ) (ih₂ ρ) (ihM ρ)
  | sigma _ _ ihA ihB => intro _ ρ; exact .sigma (ihA ρ) (ihB ρ.up)
  | pair _ _ iha ihb => intro _ ρ; exact .pair (iha ρ) (ihb ρ)
  | spread _ _ _ iha ihb ihM => intro _ ρ; exact .spread (iha ρ) (ihb ρ.up) (ihM ρ)
  | beta _ _ iha ihb =>
    intro _ ρ; rw [Tm.rename_inst]; exact .beta (iha ρ.up) (ihb ρ)
  | unitBeta _ ihb => intro _ ρ; exact .unitBeta (ihb ρ)
  | boxBeta _ _ iha ihb =>
    intro _ ρ; rw [Tm.rename_inst]; exact .boxBeta (iha ρ) (ihb ρ.up)
  | case₁Beta _ _ iha ihb => intro _ ρ; exact .case₁Beta (iha ρ) (ihb ρ)
  | case₂Beta _ _ iha ihb => intro _ ρ; exact .case₂Beta (iha ρ) (ihb ρ)
  | spreadBeta _ _ _ ih₀ ih₁ ihb =>
    intro _ ρ
    simp only [Tm.rename, Tm.rename_inst]
    exact .spreadBeta (ih₀ ρ) (ih₁ ρ) (ihb ρ.up)

/-- Pointwise parallel reduction of substitutions goes under a binder. -/
theorem up {m n : Nat} {σ τ : Subst Q m n} (h : ∀ i, Par (σ i) (τ i)) :
    ∀ i, Par (σ.up i) (τ.up i)
  | ⟨0, _⟩ => .var 0
  | ⟨_ + 1, _⟩ => (h _).rename Fin.succ

theorem subst {m : Nat} {a b : Tm Q m} (h : Par a b) :
    ∀ {n : Nat} {σ τ : Subst Q m n}, (∀ i, Par (σ i) (τ i)) →
      Par (a.subst σ) (b.subst τ) := by
  induction h with
  | var i => intro _ σ τ hσ; exact hσ i
  | type => intro _ σ τ hσ; exact .type
  | unitTy => intro _ σ τ hσ; exact .unitTy
  | unit => intro _ σ τ hσ; exact .unit
  | letUnit _ _ _ iha ihb ihM => intro _ σ τ hσ; exact .letUnit (iha hσ) (ihb hσ) (ihM hσ)
  | pi _ _ ihA ihB => intro _ σ τ hσ; exact .pi (ihA hσ) (ihB (up hσ))
  | lam _ _ ihA iha => intro _ σ τ hσ; exact .lam (ihA hσ) (iha (up hσ))
  | app _ _ iha ihb => intro _ σ τ hσ; exact .app (iha hσ) (ihb hσ)
  | boxTy _ ihA => intro _ σ τ hσ; exact .boxTy (ihA hσ)
  | box _ iha => intro _ σ τ hσ; exact .box (iha hσ)
  | letBox _ _ _ iha ihb ihM =>
    intro _ σ τ hσ; exact .letBox (iha hσ) (ihb (up hσ)) (ihM hσ)
  | sum _ _ ih₁ ih₂ => intro _ σ τ hσ; exact .sum (ih₁ hσ) (ih₂ hσ)
  | inj₁ _ iha => intro _ σ τ hσ; exact .inj₁ (iha hσ)
  | inj₂ _ iha => intro _ σ τ hσ; exact .inj₂ (iha hσ)
  | case _ _ _ _ iha ih₁ ih₂ ihM =>
    intro _ σ τ hσ; exact .case (iha hσ) (ih₁ hσ) (ih₂ hσ) (ihM hσ)
  | sigma _ _ ihA ihB => intro _ σ τ hσ; exact .sigma (ihA hσ) (ihB (up hσ))
  | pair _ _ iha ihb => intro _ σ τ hσ; exact .pair (iha hσ) (ihb hσ)
  | spread _ _ _ iha ihb ihM =>
    intro _ σ τ hσ; exact .spread (iha hσ) (ihb (up hσ)) (ihM hσ)
  | beta _ _ iha ihb =>
    intro _ σ τ hσ; rw [Tm.subst_inst]; exact .beta (iha (up hσ)) (ihb hσ)
  | unitBeta _ ihb => intro _ σ τ hσ; exact .unitBeta (ihb hσ)
  | boxBeta _ _ iha ihb =>
    intro _ σ τ hσ; rw [Tm.subst_inst]; exact .boxBeta (iha hσ) (ihb (up hσ))
  | case₁Beta _ _ iha ihb => intro _ σ τ hσ; exact .case₁Beta (iha hσ) (ihb hσ)
  | case₂Beta _ _ iha ihb => intro _ σ τ hσ; exact .case₂Beta (iha hσ) (ihb hσ)
  | spreadBeta _ _ _ ih₀ ih₁ ihb =>
    intro _ σ τ hσ
    simp only [Tm.subst, Tm.subst_inst]
    exact .spreadBeta (ih₀ hσ) (ih₁ hσ) (ihb (up hσ))

theorem inst {n : Nat} {b b' : Tm Q (n + 1)} {a a' : Tm Q n} (hb : Par b b') (ha : Par a a') :
    Par (b.inst a) (b'.inst a') :=
  hb.subst fun i => match i with
    | ⟨0, _⟩ => ha
    | ⟨_ + 1, _⟩ => .var _

/-- Every parallel reduct of `a` reduces to the complete development of `a`. -/
theorem triangle {n : Nat} {a b : Tm Q n} (h : Par a b) : Par b a.dev := by
  induction h with
  | var i => exact .var i
  | type => exact .type
  | unitTy => exact .unitTy
  | unit => exact .unit
  | letUnit ha _ _ iha ihb ihM =>
    cases ha
    case unit => exact .unitBeta ihb
    all_goals exact .letUnit iha ihb ihM
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ ihA iha => exact .lam ihA iha
  | app ha _ iha ihb =>
    cases ha
    case lam => cases iha with | lam _ iha => exact .beta iha ihb
    all_goals exact .app iha ihb
  | boxTy _ ihA => exact .boxTy ihA
  | box _ iha => exact .box iha
  | letBox ha _ _ iha ihb ihM =>
    cases ha
    case box => cases iha with | box iha => exact .boxBeta iha ihb
    all_goals exact .letBox iha ihb ihM
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | inj₁ _ iha => exact .inj₁ iha
  | inj₂ _ iha => exact .inj₂ iha
  | case ha _ _ _ iha ih₁ ih₂ ihM =>
    cases ha
    case inj₁ => cases iha with | inj₁ iha => exact .case₁Beta iha ih₁
    case inj₂ => cases iha with | inj₂ iha => exact .case₂Beta iha ih₂
    all_goals exact .case iha ih₁ ih₂ ihM
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | pair _ _ iha ihb => exact .pair iha ihb
  | spread ha _ _ iha ihb ihM =>
    cases ha
    case pair => cases iha with | pair ih₀ ih₁ => exact .spreadBeta ih₀ ih₁ ihb
    all_goals exact .spread iha ihb ihM
  | beta _ _ iha ihb => exact iha.inst ihb
  | unitBeta _ ihb => exact ihb
  | boxBeta _ _ iha ihb => exact ihb.inst iha
  | case₁Beta _ _ iha ihb => exact .app ihb iha
  | case₂Beta _ _ iha ihb => exact .app ihb iha
  | spreadBeta _ _ _ ih₀ ih₁ ihb => exact .app (ihb.inst ih₀) ih₁

/-- The diamond property. -/
theorem diamond {n : Nat} {a b c : Tm Q n} (hb : Par a b) (hc : Par a c) :
    ∃ d, Par b d ∧ Par c d :=
  ⟨a.dev, hb.triangle, hc.triangle⟩

end Par

namespace Pars

theorem single {n : Nat} {a b : Tm Q n} (h : Par a b) : Pars a b := .step h (.refl b)

theorem trans {n : Nat} {a b c : Tm Q n} (hab : Pars a b) (hbc : Pars b c) : Pars a c := by
  induction hab with
  | refl => exact hbc
  | step h _ ih => exact .step h (ih hbc)

/-- A map that preserves `Par` preserves `Pars`. -/
theorem map {m n : Nat} {f : Tm Q m → Tm Q n} (hf : ∀ {a b : Tm Q m}, Par a b → Par (f a) (f b))
    {a b : Tm Q m} (h : Pars a b) : Pars (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hf h) ih

theorem strip {n : Nat} {a b c : Tm Q n} (hb : Par a b) (hc : Pars a c) :
    ∃ d, Pars b d ∧ Par c d := by
  induction hc generalizing b with
  | refl => exact ⟨b, .refl b, hb⟩
  | step h _ ih =>
    obtain ⟨e, hbe, hae⟩ := hb.diamond h
    obtain ⟨d, hed, hcd⟩ := ih hae
    exact ⟨d, .step hbe hed, hcd⟩

/-- Confluence of parallel reduction. -/
theorem confluence {n : Nat} {a b c : Tm Q n} (hb : Pars a b) (hc : Pars a c) :
    ∃ d, Pars b d ∧ Pars c d := by
  induction hb generalizing c with
  | refl => exact ⟨c, hc, .refl c⟩
  | step h _ ih =>
    obtain ⟨e, hae, hce⟩ := strip h hc
    obtain ⟨d, hbd, hed⟩ := ih hae
    exact ⟨d, hbd, .step hce hed⟩

end Pars

end Gradc
