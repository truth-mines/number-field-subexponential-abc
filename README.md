# Unconditional Sub-Exponential `abc` Inequality over Arbitrary Algebraic Number Fields

A standalone Lean 4 (`v4.35.0`) formalization over Mathlib proving an **unconditional sub-exponential `abc` inequality over every fixed algebraic number field $K$**, with zero hypotheses on the class number, unit rank, or prime factors of solutions, and without Baker's theory of linear forms in logarithms.

## Mathematical Context and Results

For an algebraic number field $K$ (`[Field K] [NumberField K]`) of degree $n = [K : \mathbb{Q}]$, define for $x \in K$:

- **Absolute logarithmic Weil height** (`NumberFieldSubexponentialAbc.absoluteLogHeight`):
  $$h_K(x) := \frac{\mathrm{Height.logHeight}_1(x)}{[K : \mathbb{Q}]}.$$
  Over $K = \mathbb{Q}$, for coprime integers $p, q$ with $q \ne 0$, $h_{\mathbb{Q}}(p/q) = \log \max(|p|, |q|)$.
- **Degree-normalized logarithmic radical** (`NumberFieldSubexponentialAbc.logarithmicRadical`):
  $$r_K(x) := \frac{1}{[K : \mathbb{Q}]} \sum_{\substack{\mathfrak{p} \in \operatorname{Spec}^1(\mathcal{O}_K) \\ v_{\mathfrak{p}}(x) \ne 1 \;\lor\; v_{\mathfrak{p}}(1 - x) \ne 1}} \log N_{K/\mathbb{Q}}(\mathfrak{p}).$$
  For $x \in K \setminus \{0, 1\}$, both $x$ and $1 - x$ have finite multiplicative support, so the sum is finite. Over $\mathbb{Q}$, for coprime nonzero integers $a + b = c$ and $x = a/c$, $r_{\mathbb{Q}}(a/c) = \sum_{p \mid abc} \log p = \log \operatorname{rad}(abc)$.

### Prior Literature

- **Over $\mathbb{Q}$**: Classical bounds via Baker's method (Stewart–Tijdeman 1986; Stewart–Yu 1991, 2001) yield $\log c \ll_\varepsilon \operatorname{rad}(abc)^{1/3 + \varepsilon}$, i.e., $\log^+ \log c \le (\frac{1}{3} + \varepsilon)\log \operatorname{rad}(abc) + O_\varepsilon(1)$ (exponential in $\log \operatorname{rad}(abc)$). Recently, Ruiyi Zhang (2026, `PALOMAR-2026-11-20-000026`, `doi:10.5281/zenodo.24407806`) and Hector Pasten (2026, `arXiv:2612.02284`, unrefereed preprint) broke the exponential barrier unconditionally over $\mathbb{Q}$, with Pasten obtaining $\log \log c \ll (\log \operatorname{rad}(abc)) / \log\log \operatorname{rad}(abc)$.
- **Over arbitrary number fields $K$**: The standing published unconditional bounds of Győry–Yu (2006, `doi:10.4064/aa123-1-2`) and Győry (2008, `doi:10.4064/aa133-3-6`; 2022, `doi:10.5486/PMD.2022.9431`) via linear forms in logarithms remained exponential in the logarithmic radical:
  $$\log^+ h_K(x) \ll_K 1 + r_K(x), \qquad \text{i.e., } h_K(x) \ll_K \exp(C_K \, r_K(x)).$$
  Prior sub-exponential bounds over number fields imposed restrictions on prime factors (e.g., Scoones 2024, `doi:10.1112/mtk.12230`, `arXiv:2111.07791`).

### Headline Theorems Formalized

This formalization breaks the Győry–Yu / Győry exponential barrier unconditionally for **every** fixed algebraic number field $K$, proving three headline theorems in `Challenge.lean` / `Solution.lean`:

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

## Proof Architecture

The proof adapts the weighted-interpolation / determinant-contraction framework from $\mathbb{Q}$ to arbitrary algebraic number fields $K$ using purely elementary analytic estimates, linear algebra over characteristic-zero fields, the adelic Product Formula, class-group and Dirichlet unit balancing, and a measure-free $\mathbb{Z}$-basis shell pigeonhole argument:

| Module | Role |
|---|---|
| `Challenge.lean` | Self-contained, Mathlib-only specification of `absoluteLogHeight`, `logarithmicRadical`, and the 3 headline theorems (`0` `_private` constants). |
| `NumberFieldSubexponentialAbc/ChallengeDefs.lean` | Byte-identical copy of the header and definitions in `Challenge.lean`. |
| `NumberFieldSubexponentialAbc/ArcsAndPrimes.lean` | Elementary Chebyshev dyadic prime count (`card_primes_Ioc_dyadic_gt`) and Fejér cosine-kernel second-moment arc selection (`exists_good_prime_and_arc_points`). |
| `NumberFieldSubexponentialAbc/WeightedInjectivity.lean` | Weighted-degree polynomial injectivity on `gridV`, combinatorial row-count bounds, and row linear independence / non-singular square minor existence for the Pasten interpolation matrix over any characteristic-zero field. |
| `NumberFieldSubexponentialAbc/AdelicDeterminantBound.lean` | Finite binomial row reduction and global Product Formula (`NumberField.prod_abs_eq_one`) adelic determinant contraction bound (`adelic_height_determinant_bound`) with no class-number, unit-rank, or coprimality assumptions. |
| `NumberFieldSubexponentialAbc/MinkowskiShellAndGenerators.lean` | $S_3$-involution $y = x/(x - 1)$, Dedekind prime-ideal count bound, unit-balanced principal generator decomposition via `NumberField.classNumber`, torsion order, and `NumberField.Units.basisOfIsMaxRank`, and measure-free $\mathbb{Z}$-basis shell with joint residue / polar-box / fractional-part pigeonholing. |
| `NumberFieldSubexponentialAbc/SubexponentialBound.lean` | Unified adelic proximity extraction, projective tuple height upper bound, and proofs of the 3 headline theorems (`number_field_abc_subexponential_quantitative`, `number_field_abc_subexponential`, `number_field_abc_triple_subexponential`). |
| `NumberFieldSubexponentialAbc.lean` / `Solution.lean` | Root library and Palomar Comparator solution entry point. |

## Scope Boundaries

- **$\log\log W$ numerator factor**: Over $\mathbb{Q}$, Pasten (`arXiv:2612.02284`) proves $\log\log c \ll (\log R) / \log\log R = W / \log W$ (where $R = \operatorname{rad}(abc)$ and $W = \log R$), whereas our quantitative theorem over arbitrary number fields $K$ proves $\log^+ h_K(x) \le C_K \cdot (W \log\log W) / \log W$ for $W = \max(r_K(x), 16)$. This strictly breaks the exponential barrier ($o(W)$, implying the $\varepsilon$-sub-exponential bound for every $\varepsilon > 0$); removing the $\log\log W$ factor over arbitrary $K$ remains open.
- **Field dependence of constants**: The constants $C_K$ and $C = C(K, \varepsilon)$ depend on the fixed number field $K$ (not uniform across varying number fields), and are existentially quantified in the headline theorem statements (constructed explicitly in the proof from field invariants `[K : ℚ]`, class number, torsion order, fundamental unit heights, and shell archimedean factor, without optimizing numerical magnitude).
- **Linear `abc` conjecture**: The linear Oesterlé–Masser–Vojta `abc` conjecture over number fields ($h_K(x) \le (1 + \varepsilon) r_K(x) + C_{K, \varepsilon}$, Vojta 1987) remains open and outside scope.

## Verification

Requires Lean 4 `v4.35.0` (managed by `elan` via `lean-toolchain`):

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

All three headline theorems in `comparator.json` depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## License

MIT License (see `LICENSE`).
