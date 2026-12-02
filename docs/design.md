# Design

gradc is a Lean 4 formalisation working towards a core calculus for
Dependent Haskell that has both GHC's linear types and dependent types: a
graded dependent type theory (GraD) with System DC's explicit coercions and
GHC's multiplicities. No published calculus has all three; GHC's roadmap
lists "a new formalism for Core that can accommodate both linear types and
dependent types" as open research.

## Stages

1. **GraD.** The graded dependent calculus of Choudhury, Eades, Eisenberg and
   Weirich (POPL 2021), as specified by their Coq artifact. It calibrates the
   infrastructure and the proof workflow on a system already known to be
   sound. Target theorems: regularity, weakening, substitution,
   preservation, progress (the artifact's Lemmas 7.1–7.5).
2. **Conversion, proved.** The artifact assumes its β-equivalence as axioms
   (`beta.v`). Here it is a hypothesis of stage 1 and then discharged: define
   β-conversion and prove the laws, through parallel reduction and
   Church–Rosser.
3. **Coercions.** Replace conversion by explicit, irrelevant coercions in the
   style of System DC, starting with homogeneous equality.
4. **Multiplicities.** Grade variables and submultiplicity as GHC has them, so
   that the system contains today's Linear Haskell.

Laziness (Linear Core, POPL 2026) and the preservation of grades by GHC's
optimisations come after.

People write the definitions and review every change to them; the proofs
can be written by models. A proof of the wrong statement is the main risk, so
before a stage's proofs, its rules are checked against an executable
reference (a type checker and evaluator, with property tests of preservation
and progress on generated terms).

## The source for stage 1

Stage 1 follows `GraD/src/dqtt.ott` and `dqtt_ott.v` in
[sweirich/graded-haskell](https://github.com/sweirich/graded-haskell), the
artifact the paper's Coq proofs are about, rather than the paper's
Section 7. The differences from the paper:

- a graded box `□_q A` with `box_q a` and `let box`;
- each eliminator carries its motive as a term, `λ^r A. B`, with the
  scrutinee abstracted in `B`;
- the branches of `case` are functions, and the body of `spread` is a
  function of the second component;
- multiplication of grades need not be commutative, and `≤` is a preorder.

`Type : Type` makes the system inconsistent as a logic. That does not touch
the syntactic results, and a stratified universe is not what GHC has.

## Representation

**Well-scoped de Bruijn indices.** `Tm Q n` is a term over `n` variables,
index 0 the innermost. Renamings `Fin m → Fin n` and substitutions
`Fin m → Tm Q n` are functions, lifted under a binder by `scons`, and
`Gradc/Subst.lean` proves the σ-calculus laws that make them compose.

- A grade vector is `Fin n → Q` over the same scope, so a typing judgement
  is `Δ ; γ ⊢ a : A` with `Δ : Ctx Q n` and `γ : GVec Q n`. The artifact's
  side condition that two graded contexts have the same variables and types
  (`⌊Γ₁⌋ = ⌊Γ₂⌋`) holds by construction, and `+`, `q · _` and `≤` on
  contexts are pointwise.
- No freshness and no cofinite quantification: substitution goals close by
  rewriting with the σ-calculus laws, which automation handles well.
  In CSLib's work on normalisation for STLC, the locally nameless parts were
  reported as the troublesome ones.
- The library is self-contained, with no Mathlib: the binder infrastructure
  is a few hundred lines, and the Lean binder libraries (CSLib, lean-subst)
  are young.

The cost: the artifact's locally nameless Coq proofs do not port line by
line, only in structure.

Notation in this document: `#i` is the variable with index `i`; `Δ ▹ A` and
`γ ▹ q` extend a context and a grade vector with a new innermost variable;
`↑a` shifts `a` by one (`Tm.wk`), `↑↑` the substitution `#i ↦ #(i+2)`;
`B[a]` instantiates the innermost variable (`Tm.inst`); `B[a · σ]` is
`B.subst (scons a σ)`; `★` is `Type`; `ε` is the empty context.

## Grades

A preordered semiring (`Gradc/Grade.lean`), with the artifact's laws:
`+` commutative and associative with unit 0; `*` associative with unit 1;
0 annihilating on both sides; `*` distributing over `+` on both sides; `≤`
reflexive and transitive, with `a ≤ b → a + c ≤ b + c`,
`a ≤ b → a * c ≤ b * c` and `a ≤ b → c * a ≤ c * b`.
`Gradc/Grade/Lin.lean` is the linearity instance `{0, 1, ω}`, where
`0 ≰ 1`.

## Reduction

Call-by-name small steps, as in the artifact:

```
a ~> a'  ⟹  a b ~> a' b
(λ^q A. a) b ~> a[b]
a ~> a'  ⟹  let unit = a in b @ M ~> let unit = a' in b @ M
let unit = unit in b @ M ~> b
a ~> a'  ⟹  let box = a in b @ M ~> let box = a' in b @ M
let box = box_q a in b @ M ~> b[a]
a ~> a'  ⟹  case_q a of b₁; b₂ @ M ~> case_q a' of b₁; b₂ @ M
case_q (inj₁ a) of b₁; b₂ @ M ~> b₁ a
case_q (inj₂ a) of b₁; b₂ @ M ~> b₂ a
a ~> a'  ⟹  spread a in b @ M ~> spread a' in b @ M
spread (a₀, a₁) in b @ M ~> b[a₀] a₁
```

## Conversion

Stage 1 is parameterised by a relation `A ≡ B` on terms of the same scope,
with the laws the artifact assumes in `beta.v`:

- an equivalence, containing `~>`;
- closed under substitution, both `A ≡ B → A[σ] ≡ B[σ]` and
  `(∀ i, σ i ≡ τ i) → A[σ] ≡ A[τ]`;
- injective on type constructors: `Π^q A. B ≡ Π^q' A'. B'` gives `q = q'`,
  `A ≡ A'` and `B ≡ B'`; the same for `Σ`, `□` and `⊕`;
- consistent: two convertible values have the same head form.

Stage 2 instantiates it with β-conversion (`Beta`, below).

`Consistent` (`Gradc/Conv.lean`) is the artifact's relation with a case for
pairs added. The artifact's `consistent` has none, yet its `value` counts a
pair as a value, so its axioms `B_Refl` and `Beta_consistent`, applied to a
closed pair, give `consistent (a, b) (a, b)`, which has no proof: as written,
the axioms derive `False`. The intended relation, β-conversion, does satisfy
the corrected law.

## Typing

`Δ ; γ ⊢ a : A`. Premises that type a type are irrelevant: their grade
vectors do not reach the conclusion.

```
T-sub     Δ;γ₁ ⊢ a : A    γ₁ ≤ γ₂
          ───────────────────────
          Δ;γ₂ ⊢ a : A

T-type    ε;ε ⊢ ★ : ★

T-var     Δ;γ ⊢ A : ★
          ─────────────────────────
          Δ▹A ; (0·γ)▹1 ⊢ #0 : ↑A

T-weak    Δ;γ₁ ⊢ a : B    Δ;γ₂ ⊢ A : ★
          ────────────────────────────
          Δ▹A ; γ₁▹0 ⊢ ↑a : ↑B

T-pi      Δ;γ₁ ⊢ A : ★    Δ▹A ; γ₂▹r ⊢ B : ★
          ──────────────────────────────────
          Δ ; γ₁+γ₂ ⊢ Π^q A. B : ★

T-lam     Δ▹A ; γ₁▹q ⊢ a : B    Δ;γ₂ ⊢ A : ★
          ──────────────────────────────────
          Δ;γ₁ ⊢ λ^q A. a : Π^q A. B

T-app     Δ;γ₁ ⊢ a : Π^q A. B    Δ;γ₂ ⊢ b : A
          ───────────────────────────────────
          Δ ; γ₁ + q·γ₂ ⊢ a b : B[b]

T-conv    Δ;γ₁ ⊢ a : A    Δ;γ₂ ⊢ B : ★    A ≡ B
          ─────────────────────────────────────
          Δ;γ₁ ⊢ a : B

T-Unit    ε;ε ⊢ Unit : ★
T-unit    ε;ε ⊢ unit : Unit

T-UnitE   Δ;γ₁ ⊢ a : Unit    Δ;γ₂ ⊢ b : B[unit]    Δ▹Unit ; γ₃▹r ⊢ B : ★
          ─────────────────────────────────────────────────────────────
          Δ ; γ₁+γ₂ ⊢ let unit = a in b @ (λ^r Unit. B) : B[a]

T-Box     Δ;γ ⊢ A : ★
          ─────────────────
          Δ;γ ⊢ □_q A : ★

T-box     Δ;γ ⊢ a : A
          ────────────────────────────
          Δ ; q·γ ⊢ box_q a : □_q A

T-letbox  Δ;γ₁ ⊢ a : □_q A
          Δ▹A ; γ₂▹q ⊢ b : B[(box_q #0) · ↑]
          Δ▹□_q A ; γ₃▹r ⊢ B : ★
          ────────────────────────────────────────────────────
          Δ ; γ₁+γ₂ ⊢ let box = a in b @ (λ^r (□_q A). B) : B[a]

T-sum     Δ;γ₁ ⊢ A₁ : ★    Δ;γ₂ ⊢ A₂ : ★
          ──────────────────────────────
          Δ ; γ₁+γ₂ ⊢ A₁ ⊕ A₂ : ★

T-inj₁    Δ;γ ⊢ a : A₁    Δ;γ' ⊢ A₂ : ★
          ─────────────────────────────
          Δ;γ ⊢ inj₁ a : A₁ ⊕ A₂
          (T-inj₂ symmetrically)

T-case    1 ≤ q
          Δ;γ₁ ⊢ a : A₁ ⊕ A₂
          Δ;γ₂ ⊢ b₁ : Π^q A₁. B[(inj₁ #0) · ↑]
          Δ;γ₂ ⊢ b₂ : Π^q A₂. B[(inj₂ #0) · ↑]
          Δ▹(A₁ ⊕ A₂) ; γ₃▹r ⊢ B : ★
          ─────────────────────────────────────────────────────────────
          Δ ; q·γ₁ + γ₂ ⊢ case_q a of b₁; b₂ @ (λ^r (A₁ ⊕ A₂). B) : B[a]

T-Sigma   Δ;γ₁ ⊢ A : ★    Δ▹A ; γ₂▹r ⊢ B : ★
          ──────────────────────────────────
          Δ ; γ₁+γ₂ ⊢ Σ^q A. B : ★

T-pair    Δ;γ₁ ⊢ a : A    Δ;γ₂ ⊢ b : B[a]    Δ▹A ; γ₃▹r ⊢ B : ★
          ──────────────────────────────────────────────────────
          Δ ; q·γ₁ + γ₂ ⊢ (a, b) : Σ^q A. B

T-spread  Δ;γ₁ ⊢ a : Σ^q A₁. A₂
          Δ▹A₁ ; γ₂▹q ⊢ b : Π^1 A₂. B[(#1, #0) · ↑↑]
          Δ▹(Σ^q A₁. A₂) ; γ₃▹r ⊢ B : ★
          ────────────────────────────────────────────────────────────
          Δ ; γ₁+γ₂ ⊢ spread a in b @ (λ^r (Σ^q A₁. A₂). B) : B[a]
```

T-weak only adds the innermost variable; weakening at any position is a
lemma (the artifact's Lemma 7.3).

## Stage 1's theorems

`Gradc/Meta/` proves the artifact's Lemmas 7.1–7.5 for any conversion
relation with `ConvLaws`; each law is used somewhere, and no proof uses
`Classical.choice`.

- **Weakening and substitution** (`Meta/Subst.lean`) come from one
  induction. `SubR Γ Γ' σ g` says that `σ` takes terms over `Γ` to terms
  over `Γ'` and `g` takes their grade vectors along; it is built from `wk`
  (a new innermost variable of grade 0), `here` (the innermost variable
  replaced by `a : A` with `Δ ; δ ⊢ a : A`, so that a grade vector `γ`
  becomes `tail γ + γ₀·δ`) and `there` (under a binder). `Typing.substR`
  takes a derivation of `Γ ; γ ⊢ a : A` to one of `Γ' ; g γ ⊢ a[σ] : A[σ]`;
  `g` is additive, homogeneous and monotone, which is all the rules ask of
  it. The usual forms are its corollaries: `Typing.inst`
  (`Δ ; γ + q·δ ⊢ b[a] : B[a]`) and `Typing.weaken_under`.
- **Inversion** (`Meta/Inversion.lean`): for each type former, the
  premises; for each value, its parts and its type up to conversion, with
  the grades bounded (`q·γ' ≤ γ` for a box, `q·γa + γb ≤ γ` for a pair).
  T-weak's case needs the form back out of a renaming (`Tm.rename_eq_*`).
- **Regularity** (`Typing.regularity`): `Δ ; γ ⊢ a : A` gives
  `Δ ; γ' ⊢ A : ★` for some `γ'`.
- **Preservation** (`Typing.preservation`): a step keeps the type at the
  same grade vector. A step of an eliminator's scrutinee changes its result
  type `B[a]` by conversion, which `subst_arg` gives.
- **Progress** (`Typing.progress`): a closed typed term is a value or steps.
  Canonical forms come from inversion and `consistent`.

T-case's `1 ≤ q` is used by none of them.

## Stage 2: β-conversion

`Beta` (`Gradc/Beta.lean`) is the least equivalence that contains the six β
rules of `~>` and is closed under every term former. It is untyped, and it
reduces under binders, in arguments and in motives. `Beta.convLaws`
(`Gradc/Meta/Beta.lean`) proves the laws of `ConvLaws` for it, as stage 1
stated them, so stage 1's theorems hold of the system whose T-conv is
β-conversion with no hypothesis left (`Typing.beta_preservation`,
`Typing.beta_progress`).

- **Closure under substitution**, in the term and in the substitution, is by
  induction over the definition.
- **Church–Rosser** (`Beta.join`): convertible terms have a common reduct.
  `Gradc/Meta/Par.lean` defines parallel reduction `Par`, which contracts
  any number of a term's redexes at once, and the complete development
  `Tm.dev`, which contracts all of them. Every parallel reduct of `a`
  reduces to `dev a` in one more step (Takahashi's triangle); that gives
  `Par` the diamond property and makes its closure `Pars` confluent.
- **Injectivity and consistency**: a `Pars`-reduct of a type former or of a
  value has the same head and the same grade, so two convertible ones agree.

None of this uses the grades: `Q` is any type.

## The reference checker

`ref/` is an executable version of the rules in Haskell, polymorphic in the
grades, and the property tests stage 1's theorems are tried on first
(`nix build .#checks.<system>.ref`, or `cabal test` in `nix develop`).

The checker is bidirectional and computes the least grade vector a term can
have: a variable uses itself once, and since T-sub allows any larger vector,
a grade the rules fix (a λ's, a motive's, the `q` of let box and spread) has
to be above the least usage of its variable; case's two branches share the
least upper bound of theirs. It is sound for the rules but not complete:
`inj` and pairs are checked against a type, never inferred. A test whose
term leaves that fragment is discarded rather than failed.

Terms are generated by type and filtered by the checker, over two grade
semirings: `{0, 1, ω}`, which tests the grade bookkeeping, and the
one-element semiring, where every grade constraint holds and the generators
build motives that depend on the scrutinee, which test the substitutions in
T-letbox, T-case and T-spread. The branch types of those generators come from
the checker's own functions, so a wrong substitution in a rule shows up as a
failure of preservation. The properties: preservation with the usage not
growing, progress, regularity, weakening at the outermost variable, and
substitution (`Δ ; γ + q·δ ⊢ b[a] : B[a]`). Hand-written examples check that
the rules accept some terms and reject others for their grades: random terms
only show a rule accepting too much.

Each of seven deliberately wrong rules (the pair in T-spread's substitution
swapped, the box or the `inj` left out of T-letbox's or T-case's, T-app's
result type, and the scaling by `q` dropped from T-app, T-case and T-box)
fails the suite.

## Open

- Whether to keep the box. The paper encodes `□_q A` as `Σ^q A. Unit`; the
  artifact has it primitive. It is kept for now to match the artifact.
- Whether to formalise the artifact's heap semantics, which shows that the
  grades describe run-time use. Preservation here shows only that a step
  does not raise them. T-case's `1 ≤ q`, which stage 1's proofs do not use,
  would be tested there.
- In `{0, 1, ω}`, T-spread's `Π^1` means the body uses the second component
  exactly once: `0 ≰ 1` rules out dropping it and `ω ≰ 1` using it twice. A
  second component used freely has to be boxed. Whether that is what GHC's
  multiplicities on a pair's fields need is a question for stage 4.
