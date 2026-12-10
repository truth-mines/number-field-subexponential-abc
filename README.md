# Unconditional Sub-Exponential `abc` Inequality over Arbitrary Algebraic Number Fields

A standalone Lean 4 (`v4.35.0`) formalization over Mathlib proving an **unconditional sub-exponential `abc` inequality over every fixed algebraic number field $K$** of degree $d = [K : \mathbb{Q}]$, with zero hypotheses on the class number, unit rank, or prime factors of solutions, and without Baker's theory of linear forms in logarithms. The proof substantively adapts the weighted-interpolation and determinant-contraction framework of Hector Pasten's rational bound (`arXiv:2612.02284`, unrefereed preprint) from $\mathbb{Q}$ to arbitrary algebraic number fields $K$ via place-by-place adelic estimates, the global Product Formula, class-group and Dirichlet-unit balancing, and $\mathbb{Z}$-basis shell pigeonholing.

## Mathematical Context and Results

For an algebraic number field $K$ (`[Field K] [NumberField K]`) of degree $d = [K : \mathbb{Q}]$, define for $x \in K$:

- **Absolute logarithmic Weil height** (`NumberFieldSubexponentialAbc.absoluteLogHeight`):
  $$h_K(x) := \frac{\mathrm{Height.logHeight}_1(x)}{d}.$$
  Over $K = \mathbb{Q}$, for coprime integers $p, q$ with $q \ne 0$, $h_{\mathbb{Q}}(p/q) = \log \max(|p|, |q|)$.
- **Degree-normalized logarithmic radical** (`NumberFieldSubexponentialAbc.logarithmicRadical`):
  $$r_K(x) := \frac{1}{d} \sum_{\substack{\mathfrak{p} \in \operatorname{Spec}^1(\mathcal{O}_K) \\ v_{\mathfrak{p}}(x) \ne 1 \;\lor\; v_{\mathfrak{p}}(1 - x) \ne 1}} \log N_{K/\mathbb{Q}}(\mathfrak{p}).$$
  For $x \in K \setminus \{0, 1\}$, both $x$ and $1 - x$ have finite multiplicative support, so the sum is finite. Over $\mathbb{Q}$, for coprime nonzero integers $a + b = c$ and $x = a/c$, $r_{\mathbb{Q}}(a/c) = \sum_{p \mid abc} \log p = \log \operatorname{rad}(abc)$.

### Prior Literature

- **Over $\mathbb{Q}$**: Classical bounds via Baker's method (Stewart–Tijdeman 1986; Stewart–Yu 1991, 2001) yield $\log c \ll_\varepsilon \operatorname{rad}(abc)^{1/3 + \varepsilon}$, i.e., $\log^+ \log c \le (\frac{1}{3} + \varepsilon)\log \operatorname{rad}(abc) + O_\varepsilon(1)$ (exponential in $\log \operatorname{rad}(abc)$). Recently, Ruiyi Zhang (2026, `PALOMAR-2026-11-20-000026`, `doi:10.5281/zenodo.24407806`) and Hector Pasten (2026, `arXiv:2612.02284`, unrefereed preprint) broke the exponential barrier unconditionally over $\mathbb{Q}$, with Pasten obtaining $\log \log c \ll (\log \operatorname{rad}(abc)) / \log\log \operatorname{rad}(abc)$.
- **Over arbitrary number fields $K$**: The standing published unconditional bounds of Győry–Yu (2006, `doi:10.4064/aa123-1-2`) and Győry (2008, `doi:10.4064/aa133-3-6`; 2022, `doi:10.5486/PMD.2022.9431`) via linear forms in logarithms remained exponential in the logarithmic radical:
  $$\log^+ h_K(x) \ll_K 1 + r_K(x), \qquad \text{i.e., } h_K(x) \ll_K \exp(C_K \, r_K(x)).$$
  Prior sub-exponential bounds over number fields imposed restrictions on prime factors (e.g., Scoones 2024, `doi:10.1112/mtk.12230`, `arXiv:2111.07791`).

### Headline Theorems Formalized

This formalization adapts Pasten's rational sub-exponential `abc` framework to **every** fixed algebraic number field $K$, breaking the published Győry–Yu / Győry exponential barrier unconditionally via three headline theorems in `Challenge.lean` / `Solution.lean`:

1. **Quantitative sub-exponential `abc` bound** (`NumberFieldSubexponentialAbc.number_field_abc_subexponential_quantitative`):
   For every algebraic number field $K$, there exists $C_K > 0$ such that for all $x \in K \setminus \{0, 1\}$, letting $W = \max(r_K(x), 16)$,
   $$\log^+ h_K(x) \le C_K \cdot \frac{W \log \log W}{\log W}.$$
2. **$\varepsilon$-sub-exponential `abc` bound** (`NumberFieldSubexponentialAbc.number_field_abc_subexponential`):
   For every algebraic number field $K$ and every $\varepsilon > 0$, there exists $C > 0$ such that for all $x \in K \setminus \{0, 1\}$,
   $$h_K(x) \le C \cdot \exp\bigl(\varepsilon \cdot r_K(x)\bigr).$$
3. **Homogeneous projective $a + b = c$ form** (`NumberFieldSubexponentialAbc.number_field_abc_triple_subexponential`):
   For every algebraic number field $K$ and every $\varepsilon > 0$, there exists $C > 0$ such that for all $a, b, c \in K \setminus \{0\}$ with $a + b = c$,
   $$\frac{\mathrm{Height.logHeight}\,[a, b, c]}{[K : \mathbb{Q}]} \le C \cdot \exp\bigl(\varepsilon \cdot r_K(a / c)\bigr).$$
   Here `Height.logHeight ![a, b, c] / [K : ℚ]` is the canonical absolute projective logarithmic Weil height of $[a : b : c] \in \mathbb{P}^2(K)$, and since $1 - a/c = b/c$, $r_K(a/c)$ sums $\log N_{K/\mathbb{Q}}(\mathfrak{p}) / [K : \mathbb{Q}]$ over precisely the finite places where $v_{\mathfrak{p}}(a), v_{\mathfrak{p}}(b), v_{\mathfrak{p}}(c)$ are not all equal.

## Relation to Pasten's Rational Bound (Carryover vs. Number-Field Extension)

In `formalization.yaml`, this work is recorded in source-based provenance mode with Hector Pasten's preprint (`arXiv:2612.02284`, unrefereed preprint) under `relationship: adapts`.

### Carried over / adapted from Pasten (`arXiv:2612.02284`, over $\mathbb{Q}$)

- **Sub-exponential bound architecture**: Adapts Pasten's unconditional sub-exponential rational `abc` strategy—which proves $\log \log c \ll (\log R) / \log\log R$ over $\mathbb{Q}$ without Baker's theory—to obtain $\log^+ h_K(x) \le C_K \cdot (W \log\log W) / \log W$ and the resulting $\varepsilon$-sub-exponential bounds over every fixed algebraic number field $K$.
- **Weighted-degree polynomial interpolation and Pasten's interpolation matrix (`WeightedInjectivity.lean`)**: Retains the lattice evaluation region `gridV` ($V$) and shifted union `gridS` ($S = V \cup (V + (1, 0))$), the weighted-degree parameters `paramD` ($D = (m+1)q$) and `paramK` ($K_0 = (m+2)q$), the weighted-degree $< D$ evaluation injectivity lemma (`weighted_binomial_eval_eq_zero`, adapting Pasten's Lemma 2.1 in the integer binomial basis to any characteristic-zero field), and the $(N_0 + N_1) \times |S|$ Pasten interpolation matrix with blocks $A_{r,\nu}$ and $C_\beta$, together with its joint row linear independence and nonsingular square minor extraction (`exists_nonsingular_submatrix_pastenMatrix`).
- **Binomial row reduction and determinant-contraction contradiction (`AdelicDeterminantBound.lean`, `ArcsAndPrimes.lean`)**: Retains the mechanism of row-reducing the $C_\beta$ block against the $A_{r,\nu}$ block via finite binomial expansion (`pastenRowC_eq_binomial_sum`, `det_reducedPastenSubmatrix_eq`) to isolate weighted-degree $\ge D$ tail terms, contrasting determinant upper bounds against projective height to force a contradiction, and selecting parameters via dyadic prime counting and exponential-sum arc selection (`card_primes_Ioc_dyadic_gt`, `exists_good_prime_and_arc_points`).

### New in this number-field extension

- **Arbitrary algebraic number fields $K$ of degree $d = [K : \mathbb{Q}]$**: Extends the unconditional sub-exponential `abc` theorem from $\mathbb{Q}$ to every fixed number field $K$ (`[Field K] [NumberField K]`) with zero restrictions on class number, unit rank, or prime factors, formulated via the degree-normalized absolute logarithmic Weil height $h_K(x)$, the degree-normalized logarithmic radical $r_K(x)$ over all height-one prime ideals $\mathfrak{p} \in \operatorname{Spec}^1(\mathcal{O}_K)$, and the homogeneous projective $a + b = c$ height inequality.
- **Place-by-place adelic determinant contraction and global Product Formula (`AdelicDeterminantBound.lean`)**: Replaces $\mathbb{Q}$-specific integer divisibility and the single real absolute value with place-by-place non-archimedean ultrametric bounds (`finitePlace_det_le_active`, `finitePlace_det_le_outside`) and archimedean Leibniz bounds (`infinitePlace_det_le`) across all finite and infinite places of $K$, combined via Mathlib's global Product Formula (`NumberField.prod_abs_eq_one`) with no coprimality hypothesis between the auxiliary shell multiplier $\rho_*$ and the modulus ideal (handling arbitrary $v(\rho_*) \le 1$ via a local $\delta \le v(\rho_*)$ vs. $v(\rho_*) < \delta$ split).
- **Archimedean and non-archimedean valuation bookkeeping, class-group/unit balancing, and $\mathbb{Z}$-basis shell pigeonholing (`MinkowskiShellAndGenerators.lean`, `SubexponentialBound.lean`)**:
  - $S_3$-involution $y = x / (x - 1)$ (`abcInvolution`) and unified adelic proximity extraction (`extract_proximity_data`) capturing $\mathrm{Height.logHeight}_1(x) / d$ across finite and infinite places simultaneously while keeping $\tilde{z} = y^{h_K w_K}$ and principal generators local units at active finite places.
  - Elementary Dedekind prime-ideal count bound (`card_finset_finitePlace_le`, $|S| \le 3 d \tilde{W} / \log \tilde{W}$) with explicit $d$-dependence.
  - Class-group, torsion, and Dirichlet-unit generator balancing (`exists_generator_decomposition`) via `NumberField.classNumber`, torsion order $w_K$, and `NumberField.Units.basisOfIsMaxRank` to handle nontrivial class groups and arbitrary unit rank.
  - A measure-free $\mathbb{Z}$-basis integer shell (`exists_integer_basis_shell`) in $\mathcal{O}_K$ with uniform archimedean control at all infinite places, paired with simultaneous pigeonholing (`exists_shell_pigeonhole`) over the quotient ring $\mathcal{O}_K / \mathfrak{q}_0$, complex polar boxes $(\log |\xi|_w, \arg \xi_w)$ at every infinite place $w$, and fractional-part rounding boxes.
  - Explicit field-invariant constant construction inside the proof (`abcScaleC1`, `abcNetC`, `abcLogFloor`, `abcRadFloor`, `abcStarC`, `abcMainExpC`) tracking explicit dependence on $d = [K : \mathbb{Q}]$, class number, torsion order, fundamental-unit heights, and the shell archimedean factor (existentially quantified in the headline theorem statements).
- **Independently written Lean 4.35.0 formalization**: Written from scratch directly over Mathlib (`v4.35.0`), completely code-independent of Zhang's rational formalization (`PALOMAR-2026-11-20-000026`) and not translating any prior Lean codebase.

## Proof Architecture

The Lean development is organized into the following modules:

| Module | Role |
|---|---|
| `Challenge.lean` | Self-contained, Mathlib-only specification of `absoluteLogHeight`, `logarithmicRadical`, and the 3 headline theorems (`0` `_private` constants). |
| `NumberFieldSubexponentialAbc/ChallengeDefs.lean` | Byte-identical copy of the header and definitions in `Challenge.lean`. |
| `NumberFieldSubexponentialAbc/ArcsAndPrimes.lean` | Elementary Chebyshev dyadic prime count (`card_primes_Ioc_dyadic_gt`) and Fejér cosine-kernel second-moment arc selection (`exists_good_prime_and_arc_points`). |
| `NumberFieldSubexponentialAbc/WeightedInjectivity.lean` | Weighted-degree polynomial injectivity on `gridV` (`weighted_binomial_eval_eq_zero`), combinatorial row-count bounds, and row linear independence / nonsingular square minor existence (`exists_nonsingular_submatrix_pastenMatrix`) for the Pasten interpolation matrix over any characteristic-zero field. |
| `NumberFieldSubexponentialAbc/AdelicDeterminantBound.lean` | Finite binomial row reduction (`pastenRowC_eq_binomial_sum`, `det_reducedPastenSubmatrix_eq`) and global Product Formula (`NumberField.prod_abs_eq_one`) adelic determinant contraction bound (`adelic_height_determinant_bound`) across all finite and infinite places of $K$ with no class-number, unit-rank, or coprimality assumptions. |
| `NumberFieldSubexponentialAbc/MinkowskiShellAndGenerators.lean` | $S_3$-involution $y = x/(x - 1)$ (`abcInvolution`), Dedekind prime-ideal count bound (`card_finset_finitePlace_le`), unit-balanced principal generator decomposition (`exists_generator_decomposition`) via `NumberField.classNumber`, torsion order, and `NumberField.Units.basisOfIsMaxRank`, and measure-free $\mathbb{Z}$-basis shell (`exists_integer_basis_shell`) with joint residue / polar-box / fractional-part pigeonholing (`exists_shell_pigeonhole`). |
| `NumberFieldSubexponentialAbc/SubexponentialBound.lean` | Unified adelic proximity extraction (`extract_proximity_data`), projective tuple height upper bound (`logHeight_pastenPsi_le`), explicit $d$- and field-invariant constant assembly, and proofs of the 3 headline theorems (`number_field_abc_subexponential_quantitative`, `number_field_abc_subexponential`, `number_field_abc_triple_subexponential`). |
| `NumberFieldSubexponentialAbc.lean` / `Solution.lean` | Root library and Palomar Comparator solution entry point. |

## Scope Boundaries

- **$\log\log W$ numerator factor**: Over $\mathbb{Q}$, Pasten (`arXiv:2612.02284`) proves $\log\log c \ll (\log R) / \log\log R = W / \log W$ (where $R = \operatorname{rad}(abc)$ and $W = \log R$), whereas our quantitative theorem over arbitrary number fields $K$ proves $\log^+ h_K(x) \le C_K \cdot (W \log\log W) / \log W$ for $W = \max(r_K(x), 16)$. This strictly breaks the exponential barrier ($o(W)$, implying the $\varepsilon$-sub-exponential bound for every $\varepsilon > 0$); removing the $\log\log W$ factor over arbitrary $K$ remains open.
- **Field dependence of constants**: The constants $C_K$ and $C = C(K, \varepsilon)$ depend on the fixed number field $K$ (not uniform across varying number fields), and are existentially quantified in the headline theorem statements (constructed explicitly in the proof from $d = [K : \mathbb{Q}]$, class number, torsion order, fundamental unit heights, and the shell archimedean factor, without optimizing numerical magnitude).
- **Linear `abc` conjecture**: The linear Oesterlé–Masser–Vojta `abc` conjecture over number fields ($h_K(x) \le (1 + \varepsilon) r_K(x) + C_{K, \varepsilon}$, Vojta 1987) remains open and outside scope.
- **Provenance and literature status**: This formalization substantively adapts Pasten's rational framework (`arXiv:2612.02284`, unrefereed preprint) to arbitrary fixed number fields $K$. Automated literature checks on 2026-12-10 across arXiv, Crossref, Zenodo, and the Palomar Registry did not find a prior unconditional sub-exponential `abc` bound (informal or formalized) over arbitrary algebraic number fields $K$ without class-number, unit-rank, or prime-factor restrictions; coverage is limited to those venues, novelty outside them is not claimed, and independent human mathematical peer review has not yet been performed.

## Verification

Requires Lean 4 `v4.35.0` (managed by `elan` via `lean-toolchain`):

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

All three headline theorems in `comparator.json` depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## License

MIT License (see `LICENSE`).
