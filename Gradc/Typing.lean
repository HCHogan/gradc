import Gradc.Grade
import Gradc.Context
import Gradc.Conv

/-!
# Typing

`Typing R Δ γ a A` is GraD's `Δ ; γ ⊢ a : A`, with `R` the conversion
relation of T-conv. The rules are those of `docs/design.md`, which transcribes
the Coq artifact's `dqtt_ott.v`. A premise that types a type has a grade
vector of its own, which does not reach the conclusion.
-/

namespace Gradc

variable {Q : Type} [POSemiring Q]

open POSemiring

/-- `t · ↑`: replace the innermost variable by `t`, keep the rest. -/
abbrev under {n : Nat} (t : Tm Q (n + 1)) : Subst Q (n + 1) (n + 1) :=
  scons t (fun i => .var i.succ)

inductive Typing (R : Conv Q) : {n : Nat} → Ctx Q n → GVec Q n → Tm Q n → Tm Q n → Prop where
  | sub {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {a A : Tm Q n} :
      Typing R Δ γ₁ a A → γ₁ ≤ γ₂ →
      Typing R Δ γ₂ a A
  | type :
      Typing R .nil .nil .type .type
  | var {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {A : Tm Q n} :
      Typing R Δ γ A .type →
      Typing R (.snoc Δ A) (.cons 1 ((0 : Q) * γ)) (.var 0) A.wk
  | weak {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {a A B : Tm Q n} :
      Typing R Δ γ₁ a B → Typing R Δ γ₂ A .type →
      Typing R (.snoc Δ A) (.cons 0 γ₁) a.wk B.wk
  | pi {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {q r : Q} {A : Tm Q n} {B : Tm Q (n + 1)} :
      Typing R Δ γ₁ A .type → Typing R (.snoc Δ A) (.cons r γ₂) B .type →
      Typing R Δ (γ₁ + γ₂) (.pi q A B) .type
  | lam {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {q : Q} {A : Tm Q n} {a B : Tm Q (n + 1)} :
      Typing R (.snoc Δ A) (.cons q γ₁) a B → Typing R Δ γ₂ A .type →
      Typing R Δ γ₁ (.lam q A a) (.pi q A B)
  | app {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {q : Q} {a b A : Tm Q n} {B : Tm Q (n + 1)} :
      Typing R Δ γ₁ a (.pi q A B) → Typing R Δ γ₂ b A →
      Typing R Δ (γ₁ + q * γ₂) (.app a b) (B.inst b)
  | conv {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {a A B : Tm Q n} :
      Typing R Δ γ₁ a A → Typing R Δ γ₂ B .type → R A B →
      Typing R Δ γ₁ a B
  | unitTy :
      Typing R .nil .nil .unitTy .type
  | unit :
      Typing R .nil .nil .unit .unitTy
  | letUnit {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ γ₃ : GVec Q n} {r : Q} {a b : Tm Q n}
      {B : Tm Q (n + 1)} :
      Typing R Δ γ₁ a .unitTy → Typing R Δ γ₂ b (B.inst .unit) →
      Typing R (.snoc Δ .unitTy) (.cons r γ₃) B .type →
      Typing R Δ (γ₁ + γ₂) (.letUnit a b (.lam r .unitTy B)) (B.inst a)
  | boxTy {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {q : Q} {A : Tm Q n} :
      Typing R Δ γ A .type →
      Typing R Δ γ (.boxTy q A) .type
  | box {n : Nat} {Δ : Ctx Q n} {γ : GVec Q n} {q : Q} {a A : Tm Q n} :
      Typing R Δ γ a A →
      Typing R Δ (q * γ) (.box q a) (.boxTy q A)
  | letBox {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ γ₃ : GVec Q n} {q r : Q} {a A : Tm Q n}
      {b B : Tm Q (n + 1)} :
      Typing R Δ γ₁ a (.boxTy q A) →
      Typing R (.snoc Δ A) (.cons q γ₂) b (B.subst (under (.box q (.var 0)))) →
      Typing R (.snoc Δ (.boxTy q A)) (.cons r γ₃) B .type →
      Typing R Δ (γ₁ + γ₂) (.letBox a b (.lam r (.boxTy q A) B)) (B.inst a)
  | sum {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {A₁ A₂ : Tm Q n} :
      Typing R Δ γ₁ A₁ .type → Typing R Δ γ₂ A₂ .type →
      Typing R Δ (γ₁ + γ₂) (.sum A₁ A₂) .type
  | inj₁ {n : Nat} {Δ : Ctx Q n} {γ γ' : GVec Q n} {a A₁ A₂ : Tm Q n} :
      Typing R Δ γ a A₁ → Typing R Δ γ' A₂ .type →
      Typing R Δ γ (.inj₁ a) (.sum A₁ A₂)
  | inj₂ {n : Nat} {Δ : Ctx Q n} {γ γ' : GVec Q n} {a A₁ A₂ : Tm Q n} :
      Typing R Δ γ a A₂ → Typing R Δ γ' A₁ .type →
      Typing R Δ γ (.inj₂ a) (.sum A₁ A₂)
  | case {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ γ₃ : GVec Q n} {q r : Q} {a b₁ b₂ A₁ A₂ : Tm Q n}
      {B : Tm Q (n + 1)} :
      1 ≤ q →
      Typing R Δ γ₁ a (.sum A₁ A₂) →
      Typing R Δ γ₂ b₁ (.pi q A₁ (B.subst (under (.inj₁ (.var 0))))) →
      Typing R Δ γ₂ b₂ (.pi q A₂ (B.subst (under (.inj₂ (.var 0))))) →
      Typing R (.snoc Δ (.sum A₁ A₂)) (.cons r γ₃) B .type →
      Typing R Δ (q * γ₁ + γ₂) (.case q a b₁ b₂ (.lam r (.sum A₁ A₂) B)) (B.inst a)
  | sigma {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ : GVec Q n} {q r : Q} {A : Tm Q n} {B : Tm Q (n + 1)} :
      Typing R Δ γ₁ A .type → Typing R (.snoc Δ A) (.cons r γ₂) B .type →
      Typing R Δ (γ₁ + γ₂) (.sigma q A B) .type
  | pair {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ γ₃ : GVec Q n} {q r : Q} {a b A : Tm Q n}
      {B : Tm Q (n + 1)} :
      Typing R Δ γ₁ a A → Typing R Δ γ₂ b (B.inst a) →
      Typing R (.snoc Δ A) (.cons r γ₃) B .type →
      Typing R Δ (q * γ₁ + γ₂) (.pair a b) (.sigma q A B)
  | spread {n : Nat} {Δ : Ctx Q n} {γ₁ γ₂ γ₃ : GVec Q n} {q r : Q} {a A₁ : Tm Q n}
      {A₂ B : Tm Q (n + 1)} {b : Tm Q (n + 1)} :
      Typing R Δ γ₁ a (.sigma q A₁ A₂) →
      Typing R (.snoc Δ A₁) (.cons q γ₂) b
        (.pi 1 A₂ (B.subst (scons (.pair (.var 1) (.var 0)) shift₂))) →
      Typing R (.snoc Δ (.sigma q A₁ A₂)) (.cons r γ₃) B .type →
      Typing R Δ (γ₁ + γ₂) (.spread a b (.lam r (.sigma q A₁ A₂) B)) (B.inst a)

end Gradc
