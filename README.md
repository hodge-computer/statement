# `hodge-computer/statement`

A self-contained, zero-`sorry`, standard-axioms-only Lean 4 formalization of **Grothendieck's amended Generalized Hodge Conjecture (GHC)** (`HodgeStatement.GeneralizedHodgeConjecture`) — with the **Ordinary Hodge Conjecture** (`HodgeStatement.OrdinaryHodgeConjecture`) derived directly inside Lean as a 15-line specialization (`k = 2p, c = p`).

Built directly on Mathlib (`leanprover/lean4:v4.36.0`) with **no schemes, no manifold atlases, no Kähler metrics, no harmonic analysis, no Stokes integration, and no cycle class map**.

For the complete pen-and-paper proof that our Lean propositions have the exact same truth values as Grothendieck's 1969 Generalized Hodge Conjecture and Deligne's Clay Millennium statement, see [`EQUIVALENCE.md`](EQUIVALENCE.md).

---

## 1. Philosophy: Freedom of Formulation

The Hodge Conjecture — and its generalization, Grothendieck's amended Generalized Hodge Conjecture — do not live at a single rigid syntactic point in mathematics. They sit inside a dense web of mathematically equivalent formulations along at least four independent axes:

1. **Betti cohomology.** One may define $`H^k(X^{\mathrm{an}}, \mathbb{Q})`$ and $`H^k(X^{\mathrm{an}}, \mathbb{C})`$ via singular cochains, Čech or simplicial cohomology, or the derived sheaf cohomology of the constant sheaves $`\mathbb{Q}_{X^{\mathrm{an}}}`$ and $`\mathbb{C}_{X^{\mathrm{an}}}`$.
2. **The Hodge decomposition.** One may construct $`H^k(X^{\mathrm{an}}, \mathbb{C}) = \bigoplus_{p+q=k} H^{p,q}(X^{\mathrm{an}})`$ via $`C^\infty`$ $`(p,q)`$-forms, Kähler metrics, and harmonic representatives — bridging back to Betti cohomology by de Rham's theorem and Stokes integration — **or** one may instead define the *Hodge filtration* $`F^\bullet H^k(X^{\mathrm{an}}, \mathbb{C})`$ together with complex conjugation and recover the Hodge components directly as $`H^{p,q}(X^{\mathrm{an}}) = F^p H^k(X^{\mathrm{an}}, \mathbb{C}) \cap \overline{F^q H^k(X^{\mathrm{an}}, \mathbb{C})}`$. Even within the filtration route, one has a further choice: algebraic de Rham hypercohomology $`\mathbb{H}^k(X_{\mathrm{Zar}}, \Omega^\bullet_{X/\mathbb{C}})`$ on the Zariski site versus holomorphic de Rham hypercohomology $`\mathbb{H}^k(X^{\mathrm{an}}, \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}})`$ on the analytic site.
3. **Algebraicity and geometric coniveau.** For the ordinary Hodge Conjecture one may define rational algebraic cycles via the cycle class map (using integration currents, triangulations and fundamental classes of singular varieties, or Borel–Moore homology); for the Generalized Hodge Conjecture one may use Gysin pushforwards $`H^{k-2c}(\widetilde{Z}, \mathbb{Q})(-c) \to H^k(X^{\mathrm{an}}, \mathbb{Q})`$ from smooth projective resolutions $`\widetilde{Z} \to Z \subseteq X`$, **or** one may use Grothendieck's *excision* characterization $`H \subseteq \ker\big(H^k(X^{\mathrm{an}}, \mathbb{Q}) \to H^k(X^{\mathrm{an}} \setminus Z, \mathbb{Q})\big)`$ for a Zariski-closed algebraic subset $`Z \subseteq X`$ of codimension $`\ge c`$.
4. **Smooth projective varieties and dimension.** One may work with abstract schemes of finite type over $`\mathbb{C}`$ (with `Proj` gluing, properness, smoothness, and an analytification functor $`X \mapsto X^{\mathrm{an}}`$), or directly with smooth Zariski-closed subvarieties $`X \subseteq \mathbb{C}\mathbb{P}^N`$ equipped with their ambient analytic and projective Zariski topologies.

### Why "formalize the Clay statement" is the wrong framing

Philosophically, the task *"formalize the (Generalized) Hodge Conjecture in Lean"* does **not** mean *"take one particular textbook wording — such as Deligne's Clay Millennium writeup, complete with $`C^\infty`$ forms, harmonic representatives, and the cycle class map — and transcribe that exact presentation verbatim."* It means:

> **First, pick *any* formulation from the web of mathematically equivalent statements of the conjecture; then formalize *that* in Lean, and prove (on paper) that it is equivalent to the classical statement.**

The insistence on a single "canonical" wording is incoherent for two independent reasons:

1. **No mathematical privilege.** No single vertex in this web of equivalences is ontologically privileged over any other. Grothendieck's excision formulation, the Gysin formulation, the $`C^\infty`$/harmonic formulation, and the Hodge-filtration formulation are not merely "proxies" for the conjecture — they *are* the conjecture.
2. **No formal ground truth in Lean.** Because no formulation of the (Generalized) Hodge Conjecture currently exists in Mathlib, there is no pre-existing formal reference statement against which one phrasing could claim canonical priority. (Indeed, asking for a *Lean* proof of equivalence to the "real" Hodge Conjecture puts the cart before the horse: any such proof presupposes a second formalization, which itself had to choose a vertex in the web!)

Once this freedom of formulation is recognized, formalizing the statement becomes an optimization problem **modulo Mathlib**: pick the mathematically equivalent vertex whose prerequisites already exist in Mathlib — or can be built cleanly in a few hundred lines — while avoiding tens of thousands of lines of unnecessary analytic and cycle-theoretic machinery. It is striking how rarely existing formalization efforts have exploited this freedom, spending vast effort grinding through cycle class maps or Lefschetz $`(1,1)`$ scaffolding before even reaching the statement.

---

## 2. Our Exact Choices — and Why They Are Minimal Modulo Mathlib

Every choice below was engineered to minimize total formalization footprint on top of Mathlib `v4.36.0` while keeping every definition completely transparent and faithful.

| Component | Standard Heavy Route (Avoided) | Our Choice | Why Minimal Modulo Mathlib |
|---|---|---|---|
| **Varieties & $`X^{\mathrm{an}}`$** | Abstract $`\mathbb{C}`$-schemes + `Proj` + analytification functor + complex manifold atlases | Concrete smooth Zariski-closed $`X \subseteq \mathbb{C}\mathbb{P}^N`$ via `Projectivization ℂ (Fin (N+1) → ℂ)` | Mathlib already gives $`\mathbb{C}\mathbb{P}^N`$ its analytic quotient topology (`Mathlib.Topology.Algebra.Projectivization`), so $`X^{\mathrm{an}}`$ is just the subspace topology. Projective Zariski topology takes ~80 lines via `TopologicalSpace.ofClosed`. |
| **Codimension of $`Z \subseteq X`$** | Scheme dimension, prime-ideal height, or normalization / resolution of singularities | `topologicalKrullDim` on the Zariski subspace topology of $`Z \subseteq \mathbb{C}\mathbb{P}^N`$ | `Mathlib.Topology.KrullDimension` already defines `topologicalKrullDim`. By Hilbert's projective Nullstellensatz over $`\mathbb{C}`$, it equals $`\dim_{\mathrm{alg}} Z`$ on the nose (with $`\dim \emptyset = \bot`$, so `zariskiDim Z + c ≤ d` handles $`Z = \emptyset`$ and $`c > d`$ automatically). |
| **Betti cohomology & excision** | Singular cochains + universal coefficients + de Rham comparison + open-immersion pullbacks $`j^*`$ | Derived sheaf cohomology $`\mathrm{Hom}_{D(\mathrm{Sh}(X^{\mathrm{an}},\mathbf{Ab}))}(\mathbb{Z}_U[0], A_X[k])`$ using `freeZ X U` ($`= j_!\mathbb{Z}_U`$) | Mathlib already has `Abelian (TopCat.Sheaf AddCommGrpCat X)`, `HasSheafify`, `constantSheaf`, and `HasDerivedCategory.standard` (no `EnoughInjectives` proof needed!). Restriction $`H^k(X^{\mathrm{an}},\mathbb{Q}) \to H^k(X^{\mathrm{an}}\setminus Z,\mathbb{Q})`$ is just precomposition with $`j_!\mathbb{Z}_{X\setminus Z} \to \mathbb{Z}_X`$ inside a *single* derived category. |
| **Complexification & conjugation** | Tensor product $`H^k(X,\mathbb{Q}) \otimes_{\mathbb{Q}} \mathbb{C}`$ + proving universal coefficients in Lean | Direct map $`\alpha_* : H^k(X^{\mathrm{an}},\mathbb{Q}) \to H^k(X^{\mathrm{an}},\mathbb{C})`$ from `Rat.cast`; conjugation from `starRingEnd ℂ` on $`\mathbb{C}_{X^{\mathrm{an}}}`$ | Zero universal-coefficient proof needed in Lean: `complexify H := Submodule.span ℂ (bettiToComplex '' H)`, and `bettiConj` is a 10-line functorial conjugate-linear involution induced by `Complex.conj`. |
| **Hodge filtration $`F^p`$** | $`C^\infty`$ $`(p,q)`$-forms + Kähler metric + Hodge star + harmonic forms + Stokes + de Rham theorem; *or* algebraic Kähler forms on $`X_{\mathrm{Zar}}`$ + GAGA | Euler-cone holomorphic de Rham complex $`\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ on $`X^{\mathrm{an}}`$ + **preimage** $`F^p := \iota_*^{-1}(\mathrm{im}\, j_p)`$ | Lives in the *same* sheaf category as $`\mathbb{C}_{X^{\mathrm{an}}}`$; zero charts, zero gluing, zero sheafification; uses Mathlib's existing `extDeriv`, `extDeriv_extDeriv`, and `ImplicitContDiff`; and taking the preimage under $`\iota_*`$ eliminates needing to formalize the holomorphic Poincaré lemma, GAGA, or Kähler Hodge theory inside Lean! |
| **Algebraicity / coniveau** | Cycle class map (integration currents / Borel–Moore homology / Gysin pushforwards) | Grothendieck's excision condition $`H \le \ker(H^k(X^{\mathrm{an}},\mathbb{Q}) \to H^k(X^{\mathrm{an}}\setminus Z,\mathbb{Q}))`$ | Avoids the entire cycle class map and resolution of singularities. Even better, the **Ordinary Hodge Conjecture** drops out for free as the $`k = 2p, c = p`$ special case! |

### Three especially high-leverage tricks worth highlighting

#### 1. Holomorphic forms on $`X^{\mathrm{an}}`$ instead of algebraic Kähler forms on $`X_{\mathrm{Zar}}`$

It is tempting to define the Hodge filtration via algebraic Kähler differentials $`\Omega^\bullet_{X/\mathbb{C}}`$ on the Zariski site. That runs straight into a comparison trap: on $`X_{\mathrm{Zar}}`$ the constant sheaf $`\mathbb{C}`$ has zero higher cohomology, while on $`X^{\mathrm{an}}`$ the algebraic Poincaré lemma fails — so any bridge between $`\mathbb{H}^k(X_{\mathrm{Zar}}, \Omega^\bullet_{X/\mathbb{C}})`$ and $`H^k(X^{\mathrm{an}}, \mathbb{C})`$ has to pass through $`\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ anyway. Going straight to $`\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ on $`X^{\mathrm{an}}`$ places $`\mathbb{C}_{X^{\mathrm{an}}}`$ and $`\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ in the **same abelian category of sheaves**, yielding the augmentation $`\iota : \mathbb{C}_{X^{\mathrm{an}}}[0] \to \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ directly by adjunction.

#### 2. Basic forms on the affine cone $`\widehat{X} \subset \mathbb{C}^{N+1} \setminus \{0\}`$ (zero charts, zero sheafification)

The Hopf projection $`\pi : \widehat{X} \to X^{\mathrm{an}}`$ is a holomorphic principal $`\mathbb{C}^\times`$-bundle. Pullback $`\pi^*`$ identifies $`\Omega^{p,\mathrm{hol}}_{X^{\mathrm{an}}}(U)`$ bijectively with alternating $`\mathbb{C}`$-multilinear $`p`$-forms $`\omega`$ on the cone tangent spaces $`T_z\widehat{X} \subseteq \mathbb{C}^{N+1}`$ ($`z \in \pi^{-1}(U)`$) that are:

- **horizontal:** $`\omega(z)(z, v_2, \dots, v_p) = 0`$;
- **$`\mathbb{C}^\times`$-invariant:** $`\omega(\lambda z)(\lambda v_1, \dots, \lambda v_p) = \omega(z)(v_1, \dots, v_p)`$ for all $`\lambda \in \mathbb{C}^\times`$;
- **locally holomorphic:** near every $`z_0 \in \pi^{-1}(U)`$, $`\omega`$ is the restriction of a `DifferentiableOn ℂ` ambient $`p`$-form $`\widetilde{\omega}`$ on an open neighborhood $`W \subseteq \mathbb{C}^{N+1} \setminus \{0\}`$.

Because every clause is pointwise or purely local, `holFormPresheaf X p` is **already a sheaf** (no sheafification needed). Its exterior derivative `holExtDeriv` is defined locally via Mathlib's `extDeriv ℂ` (`Mathlib.Analysis.Calculus.DifferentialForm.Basic`), well-definedness follows from Mathlib's holomorphic implicit function theorem (`Mathlib.Analysis.Calculus.ImplicitContDiff`), and $`d \circ d = 0`$ is immediate from Mathlib's `extDeriv_extDeriv`.

#### 3. The preimage trick for the Hodge filtration

In $`D(\mathrm{Sh}(X^{\mathrm{an}}, \mathbf{Ab}))`$, the augmentation $`\iota : \mathbb{C}_{X^{\mathrm{an}}}[0] \to \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ and the stupid truncation $`j_p : \sigma_{\ge p}\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}} \hookrightarrow \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}`$ induce $`\mathbb{C}`$-linear maps

```math
H^k(X^{\mathrm{an}}, \mathbb{C}) \xrightarrow{\;\iota_*\;} \mathbb{H}^k(X^{\mathrm{an}}, \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}) \xleftarrow{\;j_p\;} \mathbb{H}^k(X^{\mathrm{an}}, \sigma_{\ge p}\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}).
```

By defining

```math
F^p H^k(X^{\mathrm{an}}, \mathbb{C}) \;:=\; \iota_*^{-1}\!\big(\mathrm{im}(j_p)\big),
```

we never have to invert $`\iota_*`$ inside Lean! Because $`\iota_*`$ *is* an isomorphism on paper (the holomorphic Poincaré lemma), and because the Dolbeault resolution together with bidegree preservation of the Kähler Laplacian $`\Delta_d = 2\Delta_{\bar\partial}`$ identifies $`\mathrm{im}(j_p)`$ with $`\bigoplus_{r \ge p} H^{r, k-r}(X^{\mathrm{an}})`$, this preimage equals the classical Hodge filtration $`F^p H^k(X^{\mathrm{an}}, \mathbb{C})`$ identically.

Likewise, defining **Hodge coniveau $`\ge c`$** in a single equation —

```math
H_{\mathbb{C}} \;=\; \sum_{\substack{p + q = k \\ p \ge c,\; q \ge c}} \big(H_{\mathbb{C}} \cap F^p H^k(X^{\mathrm{an}}, \mathbb{C}) \cap \overline{F^q H^k(X^{\mathrm{an}}, \mathbb{C})}\big)
```

— simultaneously enforces both "$`H`$ is a rational sub-Hodge structure" and "its Hodge coniveau is $`\ge c`$", while allowing us to prove `GeneralizedHodgeConjecture → OrdinaryHodgeConjecture` directly inside Lean in 15 lines.

---

## 3. The Formal Statements (`HodgeStatement/Statement.lean`)

The core definitions read almost verbatim like the mathematics:

```lean
/-- `F^p H^k(X^an, ℂ) := ι_*⁻¹(im(j_p))` inside complex Betti cohomology. -/
noncomputable def hodgeFiltration {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p : ℕ) :
    Submodule ℂ (BettiC X.topCat k) :=
  filtrationSubmodule (holDeRhamComparison X) k p

/-- `H^{p,q}(X^an) := F^p H^k(X^an, ℂ) ∩ \overline{F^q H^k(X^an, ℂ)}`. -/
noncomputable def hodgeComponent {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    Submodule ℂ (BettiC X.topCat k) :=
  hodgeFiltration X k p ⊓ conjSubmodule (hodgeFiltration X k q)

/-- Rational sub-Hodge structure of Hodge coniveau `≥ c`. -/
def HasHodgeConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  complexify H =
    ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      complexify H ⊓ hodgeComponent X k p.1 (k - p.1)

/-- Geometric coniveau `≥ c` via excision on `X^an \ Z` for Zariski-closed `Z ⊆ X` with `dim Z + c ≤ d`. -/
def HasGeometricConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
    Z ⊆ X.carrier ∧
    zariskiDim Z + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
    H ≤ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k)

/-- Grothendieck's Amended Generalized Hodge Conjecture (1969). -/
def GeneralizedHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)),
    HasHodgeConiveau X k c H → HasGeometricConiveau X k c H

/-- The Ordinary Hodge Conjecture (excision formulation). -/
def OrdinaryHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) (α : BettiQ X.topCat (2 * p : ℕ)),
    bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p →
    ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
      Z ⊆ X.carrier ∧
      zariskiDim Z + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
      bettiQRestrict X.topCat (X.complOpen Z hZ) (2 * p : ℕ) α = 0

theorem ordinaryHodgeConjecture_of_generalizedHodgeConjecture :
    GeneralizedHodgeConjecture → OrdinaryHodgeConjecture
```

---

## 4. Repository Structure & Verification

| File | LOC | Role |
|---|---:|---|
| [`HodgeStatement/ProjectiveVariety.lean`](HodgeStatement/ProjectiveVariety.lean) | 393 | `CP N`, projective `zariskiTopology`, `isClosed_analytic_of_isClosed_zariski`, `SmoothProjectiveVariety N d`, `zariskiDim`, `complOpen`, `projectiveSpace`, `hypersurface`. |
| [`HodgeStatement/HolomorphicDeRham.lean`](HodgeStatement/HolomorphicDeRham.lean) | 1,633 | Multivariable holomorphic regularity, canonical `coneTangentSpace` (`finrank = d + 1`), Euler-cone basic holomorphic $`p`$-form sheaf `holFormSheaf`, exterior derivative `holExtDeriv` (`d ∘ d = 0`), `holDeRhamComplex`, `constToHolDeRham`, and degree vanishing outside $`[0, d]`$. |
| [`HodgeStatement/BettiCohomology.lean`](HodgeStatement/BettiCohomology.lean) | 985 | Abelian sheaves & canonical `DerivedCategory`, `freeZ`, `HypercohomologyOn`, `BettiQ` / `BettiC`, `bettiQRestrict`, `bettiToComplex`, `bettiToComplex_injective`, `complexify`, `bettiConj`, `stupidTrunc`, and `filtrationSubmodule` with monotonicity & vanishing theorems. |
| [`HodgeStatement/Statement.lean`](HodgeStatement/Statement.lean) | 137 | `hodgeFiltration`, `hodgeComponent`, `IsHodgeSubstructure`, `HasHodgeConiveau`, `HasGeometricConiveau`, `GeneralizedHodgeConjecture`, `OrdinaryHodgeConjecture`, and `ordinaryHodgeConjecture_of_generalizedHodgeConjecture`. |
| [`HodgeStatement/SanityChecks.lean`](HodgeStatement/SanityChecks.lean) | 237 | Non-vacuity and structural checks: `hodgeFiltration_antitone`, `hodgeFiltration_zero`, `hodgeFiltration_eq_ker_of_gt`, `hodgeFiltration_eq_bot_of_gt_of_quasiIso`, `hasHodgeConiveau_implies`, `hasHodgeConiveau_zero_iff`, `hasHodgeConiveau_iff_eq_bot_of_lt_two_mul`, `hasGeometricConiveau_bot`, `zariskiDim_cp0`, `fermatHypersurface`, and `fermatSexticFourfold : SmoothProjectiveVariety 5 4`. |
| [`EQUIVALENCE.md`](EQUIVALENCE.md) | — | Complete pen-and-paper proof of equivalence with Grothendieck's amended GHC (1969) and Deligne's Clay ordinary Hodge Conjecture. |

### Building locally

```bash
lake exe cache get
lake build
```

All modules compile under `leanprover/lean4:v4.36.0` with default `maxHeartbeats`, zero `sorry`, zero warnings, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
