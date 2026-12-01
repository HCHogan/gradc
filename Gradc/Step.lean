import Gradc.Subst

/-!
# Reduction

Call-by-name small steps, as in the Coq artifact's `Step`: the head of an
application or the scrutinee of an eliminator steps; nothing steps under a
binder or in an argument.
-/

namespace Gradc

variable {Q : Type}

/-- `↑↑`: shift by two. -/
abbrev shift₂ {n : Nat} : Subst Q n (n + 2) := fun i => .var i.succ.succ

inductive Step : {n : Nat} → Tm Q n → Tm Q n → Prop where
  | appCong {n : Nat} {a a' b : Tm Q n} :
      Step a a' → Step (.app a b) (.app a' b)
  | beta {n : Nat} {q : Q} {A : Tm Q n} {a : Tm Q (n + 1)} {b : Tm Q n} :
      Step (.app (.lam q A a) b) (a.inst b)
  | unitCong {n : Nat} {a a' b M : Tm Q n} :
      Step a a' → Step (.letUnit a b M) (.letUnit a' b M)
  | unitBeta {n : Nat} {b M : Tm Q n} :
      Step (.letUnit .unit b M) b
  | boxCong {n : Nat} {a a' M : Tm Q n} {b : Tm Q (n + 1)} :
      Step a a' → Step (.letBox a b M) (.letBox a' b M)
  | boxBeta {n : Nat} {q : Q} {a M : Tm Q n} {b : Tm Q (n + 1)} :
      Step (.letBox (.box q a) b M) (b.inst a)
  | caseCong {n : Nat} {q : Q} {a a' b₁ b₂ M : Tm Q n} :
      Step a a' → Step (.case q a b₁ b₂ M) (.case q a' b₁ b₂ M)
  | case₁Beta {n : Nat} {q : Q} {a b₁ b₂ M : Tm Q n} :
      Step (.case q (.inj₁ a) b₁ b₂ M) (.app b₁ a)
  | case₂Beta {n : Nat} {q : Q} {a b₁ b₂ M : Tm Q n} :
      Step (.case q (.inj₂ a) b₁ b₂ M) (.app b₂ a)
  | spreadCong {n : Nat} {a a' M : Tm Q n} {b : Tm Q (n + 1)} :
      Step a a' → Step (.spread a b M) (.spread a' b M)
  | spreadBeta {n : Nat} {a₀ a₁ M : Tm Q n} {b : Tm Q (n + 1)} :
      Step (.spread (.pair a₀ a₁) b M) (.app (b.inst a₀) a₁)

/-- Types: the forms whose head is a type constructor. -/
inductive IsType : {n : Nat} → Tm Q n → Prop where
  | type {n : Nat} : IsType (n := n) .type
  | unitTy {n : Nat} : IsType (n := n) .unitTy
  | pi {n : Nat} {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)} : IsType (.pi q A B)
  | sigma {n : Nat} {q : Q} {A : Tm Q n} {B : Tm Q (n + 1)} : IsType (.sigma q A B)
  | boxTy {n : Nat} {q : Q} {A : Tm Q n} : IsType (.boxTy q A)
  | sum {n : Nat} {A₁ A₂ : Tm Q n} : IsType (.sum A₁ A₂)

/-- Values: the forms that do not step. -/
inductive Value : {n : Nat} → Tm Q n → Prop where
  | ty {n : Nat} {A : Tm Q n} : IsType A → Value A
  | unit {n : Nat} : Value (n := n) .unit
  | lam {n : Nat} {q : Q} {A : Tm Q n} {a : Tm Q (n + 1)} : Value (.lam q A a)
  | box {n : Nat} {q : Q} {a : Tm Q n} : Value (.box q a)
  | inj₁ {n : Nat} {a : Tm Q n} : Value (.inj₁ a)
  | inj₂ {n : Nat} {a : Tm Q n} : Value (.inj₂ a)
  | pair {n : Nat} {a b : Tm Q n} : Value (.pair a b)

end Gradc
