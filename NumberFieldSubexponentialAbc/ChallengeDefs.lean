module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Shared Definitions for the Sub-Exponential `abc` Inequality over Number Fields

This module mirrors the imports and definitions of `Challenge.lean` byte-for-byte so that
`Solution.lean` proves declarations with definitionally identical types while keeping
`Challenge.lean` free of project-local imports.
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

end NumberFieldSubexponentialAbc
