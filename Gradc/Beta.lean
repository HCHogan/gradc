import Gradc.Step

/-!
# β-conversion

`Beta a b` is the least equivalence that contains the six β rules of `Step`
and is closed under every term former: full β-conversion, untyped, with
reduction allowed under binders, in arguments and in motives. It is the
relation stage 2 puts in T-conv; `Gradc/Meta/Beta.lean` proves that it has
the `ConvLaws` stage 1 assumes.
-/

namespace Gradc

variable {Q : Type}

inductive Beta : {n : Nat} → Tm Q n → Tm Q n → Prop where
  | refl {n : Nat} (a : Tm Q n) : Beta a a
  | symm {n : Nat} {a b : Tm Q n} : Beta a b → Beta b a
  | trans {n : Nat} {a b c : Tm Q n} : Beta a b → Beta b c → Beta a c
  -- The β rules, as in `Step`.
  | beta {n : Nat} {q : Q} {A : Tm Q n} {a : Tm Q (n + 1)} {b : Tm Q n} :
      Beta (.app (.lam q A a) b) (a.inst b)
  | unitBeta {n : Nat} {b M : Tm Q n} :
      Beta (.letUnit .unit b M) b
  | boxBeta {n : Nat} {q : Q} {a M : Tm Q n} {b : Tm Q (n + 1)} :
      Beta (.letBox (.box q a) b M) (b.inst a)
  | case₁Beta {n : Nat} {q : Q} {a b₁ b₂ M : Tm Q n} :
      Beta (.case q (.inj₁ a) b₁ b₂ M) (.app b₁ a)
  | case₂Beta {n : Nat} {q : Q} {a b₁ b₂ M : Tm Q n} :
      Beta (.case q (.inj₂ a) b₁ b₂ M) (.app b₂ a)
  | spreadBeta {n : Nat} {a₀ a₁ M : Tm Q n} {b : Tm Q (n + 1)} :
      Beta (.spread (.pair a₀ a₁) b M) (.app (b.inst a₀) a₁)
  -- Congruence: one rule for each term former with subterms.
  | letUnit {n : Nat} {a a' b b' M M' : Tm Q n} :
      Beta a a' → Beta b b' → Beta M M' → Beta (.letUnit a b M) (.letUnit a' b' M')
  | pi {n : Nat} {q : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} :
      Beta A A' → Beta B B' → Beta (.pi q A B) (.pi q A' B')
  | lam {n : Nat} {q : Q} {A A' : Tm Q n} {a a' : Tm Q (n + 1)} :
      Beta A A' → Beta a a' → Beta (.lam q A a) (.lam q A' a')
  | app {n : Nat} {a a' b b' : Tm Q n} :
      Beta a a' → Beta b b' → Beta (.app a b) (.app a' b')
  | boxTy {n : Nat} {q : Q} {A A' : Tm Q n} :
      Beta A A' → Beta (.boxTy q A) (.boxTy q A')
  | box {n : Nat} {q : Q} {a a' : Tm Q n} :
      Beta a a' → Beta (.box q a) (.box q a')
  | letBox {n : Nat} {a a' M M' : Tm Q n} {b b' : Tm Q (n + 1)} :
      Beta a a' → Beta b b' → Beta M M' → Beta (.letBox a b M) (.letBox a' b' M')
  | sum {n : Nat} {A₁ A₁' A₂ A₂' : Tm Q n} :
      Beta A₁ A₁' → Beta A₂ A₂' → Beta (.sum A₁ A₂) (.sum A₁' A₂')
  | inj₁ {n : Nat} {a a' : Tm Q n} :
      Beta a a' → Beta (.inj₁ a) (.inj₁ a')
  | inj₂ {n : Nat} {a a' : Tm Q n} :
      Beta a a' → Beta (.inj₂ a) (.inj₂ a')
  | case {n : Nat} {q : Q} {a a' b₁ b₁' b₂ b₂' M M' : Tm Q n} :
      Beta a a' → Beta b₁ b₁' → Beta b₂ b₂' → Beta M M' →
      Beta (.case q a b₁ b₂ M) (.case q a' b₁' b₂' M')
  | sigma {n : Nat} {q : Q} {A A' : Tm Q n} {B B' : Tm Q (n + 1)} :
      Beta A A' → Beta B B' → Beta (.sigma q A B) (.sigma q A' B')
  | pair {n : Nat} {a a' b b' : Tm Q n} :
      Beta a a' → Beta b b' → Beta (.pair a b) (.pair a' b')
  | spread {n : Nat} {a a' M M' : Tm Q n} {b b' : Tm Q (n + 1)} :
      Beta a a' → Beta b b' → Beta M M' → Beta (.spread a b M) (.spread a' b' M')

end Gradc
