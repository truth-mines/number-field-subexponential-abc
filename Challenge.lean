module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Unconditional Sub-Exponential `abc` Inequality over Arbitrary Algebraic Number Fields

This challenge file specifies the definitions and headline theorems proving an unconditional
sub-exponential `abc` inequality over every fixed algebraic number field `K`
(`[Field K] [NumberField K]`), with no hypotheses on class number, unit rank, or prime factors:

- **Quantitative sub-exponential `abc` bound** (`number_field_abc_subexponential_quantitative`):
  for every algebraic number field `K`, there exists `C_K > 0` such that for all `x ∈ K \ {0, 1}`
  with `W = max (logarithmicRadical x) 16`,
  `Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`.
- **`ε`-sub-exponential `abc` bound** (`number_field_abc_subexponential`):
  for every algebraic number field `K` and every `ε > 0`, there exists `C > 0` such that for all
  `x ∈ K \ {0, 1}`, `absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)`.
- **Homogeneous projective `a + b = c` form** (`number_field_abc_triple_subexponential`):
  for every algebraic number field `K` and every `ε > 0`, there exists `C > 0` such that for all
  `a, b, c ∈ K \ {0}` with `a + b = c`,
  `Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤ C * Real.exp (ε * logarithmicRadical (a / c))`.

## Definition and scope notes

- `absoluteLogHeight x = Height.logHeight₁ x / [K : ℚ]` is the degree-normalized absolute
  logarithmic Weil height built directly on Mathlib's `Height.logHeight₁`.
- `logarithmicRadical x` sums `log N_{K/ℚ}(𝔭)` over all height-one prime ideals `𝔭` of `𝓞 K`
  where `v_𝔭(x) ≠ 1` or `v_𝔭(1 - x) ≠ 1`, divided by `[K : ℚ]`. For `x ∈ K \ {0, 1}`, both `x`
  and `1 - x` are nonzero, so the support of the `finsum` is finite. For `a, b, c ∈ K \ {0}` with
  `a + b = c`, `x = a / c` satisfies `1 - x = b / c`, so `v_𝔭(x) ≠ 1 ∨ v_𝔭(1 - x) ≠ 1` holds
  precisely at the finite places where `v_𝔭(a)`, `v_𝔭(b)`, `v_𝔭(c)` are not all equal.
- In `number_field_abc_subexponential_quantitative`, the floor `W = max (logarithmicRadical x) 16`
  ensures `W ≥ 16 > e^2`, so `Real.log W > 2` and `Real.log (Real.log W) > 0` everywhere.
- Scope boundaries: the quantitative exponent carries a `log (log W)` numerator factor (compared
  to `W / log W` over `ℚ` in Pasten, arXiv:2612.02284); the constants `C_K` and `C` depend on `K`
  (not uniform across varying number fields); and the linear Masser–Oesterlé–Vojta `abc`
  conjecture over number fields remains open and outside scope.
-/

@[expose] public section

namespace NumberFieldSubexponentialAbc

open scoped Classical NumberField

/-- Absolute logarithmic height `h_K(x) = Height.logHeight₁ x / [K : ℚ]` of an element `x` of an
algebraic number field `K`. Normalized by the degree `[K : ℚ]`, this coincides with the standard
absolute logarithmic Weil height: over `ℚ`, `h_ℚ(p / q) = log max(|p|, |q|)` for coprime integers
`p, q` with `q ≠ 0`. -/
noncomputable def absoluteLogHeight {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)

/-- Degree-normalized logarithmic radical `r_K(x) = log rad_K(x, 1 - x, 1)` of `x ∈ K`: the sum
of `log N_{K/ℚ}(𝔭)` over all nonzero prime ideals `𝔭` of `𝓞 K` at which `x` or `1 - x` fails to
be a `𝔭`-adic unit, divided by `[K : ℚ]`. For `x ∈ K \ {0, 1}`, only finitely many prime ideals
contribute to the `finsum`. Over `ℚ`, for coprime nonzero integers `a + b = c` and `x = a / c`,
this equals `∑_{p ∣ abc} log p = log rad(abc)`. -/
noncomputable def logarithmicRadical {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    if v.valuation K x ≠ 1 ∨ v.valuation K (1 - x) ≠ 1 then
      Real.log (Ideal.absNorm v.asIdeal : ℝ)
    else 0) / (Module.finrank ℚ K : ℝ)

/-- **Quantitative Unconditional Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
For every algebraic number field `K` (`[Field K] [NumberField K]`), there exists `C_K > 0` such
that for all `x ∈ K \ {0, 1}` with `W = max (logarithmicRadical x) 16`,
`Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`. -/
theorem number_field_abc_subexponential_quantitative
    (K : Type*) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤
          C_K * (W * Real.log (Real.log W) / Real.log W) := by
  sorry

/-- **`ε`-Sub-Exponential `abc` Bound over Arbitrary Algebraic Number Fields**:
For every algebraic number field `K` (`[Field K] [NumberField K]`) and every `ε > 0`, there exists
`C > 0` such that for all `x ∈ K \ {0, 1}`,
`absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)`. -/
theorem number_field_abc_subexponential
    (K : Type*) [Field K] [NumberField K] :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x) := by
  sorry

/-- **Homogeneous Projective `a + b = c` Sub-Exponential `abc` Theorem over Number Fields**:
For every algebraic number field `K` (`[Field K] [NumberField K]`) and every `ε > 0`, there exists
`C > 0` such that for all `a, b, c ∈ K \ {0}` satisfying `a + b = c`,
`Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤ C * Real.exp (ε * logarithmicRadical (a / c))`. -/
theorem number_field_abc_triple_subexponential
    (K : Type*) [Field K] [NumberField K] :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (a b c : K), a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
          Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤
            C * Real.exp (ε * logarithmicRadical (a / c)) := by
  sorry

end NumberFieldSubexponentialAbc
