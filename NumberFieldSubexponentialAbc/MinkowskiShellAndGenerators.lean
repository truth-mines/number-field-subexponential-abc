module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import NumberFieldSubexponentialAbc.AdelicDeterminantBound
public import NumberFieldSubexponentialAbc.ChallengeDefs
/-!
# Unit-Balanced Generators, Integer Basis Shells, and Adelic Pigeonhole over Number Fields

This module develops the arithmetic infrastructure over an arbitrary algebraic number field `K`
(`[Field K] [NumberField K]`, with zero class-number or unit-rank hypotheses) connecting the
adelic determinant contraction (`adelic_height_determinant_bound`) to the canonical absolute
logarithmic height and logarithmic radical of an element `x ∈ K \ {0, 1}`:

1. **Canonical Number-Field `abc` Invariants & Involution (`absoluteLogHeight`,
   `logarithmicRadical`, `abcInvolution`)**:
   Defines the degree-normalized absolute logarithmic height and logarithmic radical over `K`,
   proves invariance of `logarithmicRadical` and bounded shift of `Height.logHeight₁` under the
   involution `y = x / (x - 1)`, and establishes the elementary Dedekind prime-ideal count bound
   `#S ≤ 3 * [K : ℚ] * W̃ / log W̃`.
2. **Unit-Balanced Principal Generators (`exists_generator_decomposition`)**:
   Uses `NumberField.classNumber K`, `Fintype.card (NumberField.Units.torsion K)`, and
   `NumberField.Units.basisOfIsMaxRank` (`isMaxRank_fundSystem K`) to express
   `z̃ = y ^ (h_K * w_K)` as an exact power product of algebraic-integer generators with
   controlled logarithmic heights and exponent bounds.
3. **Unified Proximity Extraction & Tuple Height Upper Bound**:
   Extracts finite-place ideal powers and archimedean proximity weights from `y - 1 = (x - 1)⁻¹`
   capturing `Height.logHeight₁ x / d` up to radical rounding, and bounds
   `Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)` across `PastenCol`.
4. **Measure-Free Integer Basis Shell & Joint Residue-Polar-Box Pigeonhole**:
   Constructs an explicit `ℤ`-basis shell `B_shell ⊆ 𝓞 K` satisfying `B_arch / 3 ≤ w(α) ≤ B_arch`
   at every infinite place `w`, and pigeonholes pairs `(j, α) ∈ [1, J] × B_shell` simultaneously
   across `𝓞 K ⧸ 𝔮₀`, complex polar boxes `(log |ξ|_w, arg ξ_w)`, and fractional-part rounding
   boxes.
-/

set_option autoImplicit false

@[expose] public section

namespace NumberFieldSubexponentialAbc

open scoped Classical Finset BigOperators NumberField

/-! ## Section 1: Canonical Number-Field `abc` Invariants, Involution, and Prime-Ideal Count -/

lemma finrank_rat_pos (K : Type*) [Field K] [NumberField K] :
    0 < Module.finrank ℚ K := by
  have h := NumberField.totalWeight_pos K
  rwa [NumberField.totalWeight_eq_finrank] at h

lemma finrank_rat_cast_pos (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast finrank_rat_pos K

lemma absoluteLogHeight_nonneg {K : Type*} [Field K] [NumberField K] (x : K) :
    0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (finrank_rat_cast_pos K).le

lemma logHeight₁_eq_finrank_mul_absoluteLogHeight {K : Type*} [Field K] [NumberField K] (x : K) :
    Height.logHeight₁ x = (Module.finrank ℚ K : ℝ) * absoluteLogHeight x := by
  unfold absoluteLogHeight
  exact (mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne').symm

/-- Equivalence between `HeightOneSpectrum.valuation K x = 1` and `(FinitePlace.mk v) x = 1`
(valid for all `x : K`, including `x = 0` where both sides are `0 ≠ 1`). -/
lemma heightOneSpectrum_valuation_eq_one_iff {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    v.valuation K x = 1 ↔ (NumberField.FinitePlace.mk v) x = 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
    push_cast
    rw [zpow_eq_one_iff_right₀ (Nat.cast_nonneg' _)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne')]
    constructor
    · intro h
      rw [h, WithZero.log_one]
    · intro h
      have hne : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      rw [← WithZero.exp_log hne, h, WithZero.exp_zero]

/-- Finite set of finite places of `K` at which `x` or `1 - x` fails to be a local unit. -/
noncomputable def abcFinSupport {K : Type*} [Field K] [NumberField K]
    (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : Finset (NumberField.FinitePlace K) :=
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  ((NumberField.FinitePlace.hasFiniteMulSupport hx0).union
    (NumberField.FinitePlace.hasFiniteMulSupport h1x)).toFinset

lemma mem_abcFinSupport_iff {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (v : NumberField.FinitePlace K) :
    v ∈ abcFinSupport x hx0 hx1 ↔ v x ≠ 1 ∨ v (1 - x) ≠ 1 := by
  unfold abcFinSupport
  simp [Function.mem_mulSupport]

/-- Expresses `[K : ℚ] * logarithmicRadical x` as an explicit finite sum over
`abcFinSupport x hx0 hx1`. -/
lemma finrank_mul_logarithmicRadical_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (Module.finrank ℚ K : ℝ) * logarithmicRadical x =
      ∑ v ∈ abcFinSupport x hx0 hx1,
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  unfold logarithmicRadical
  rw [mul_div_cancel₀ _ (finrank_rat_cast_pos K).ne']
  rw [← finsum_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := K))]
  have hterm :
      (fun v : NumberField.FinitePlace K =>
        if (NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K x ≠ 1 ∨
            (NumberField.FinitePlace.equivHeightOneSpectrum v).valuation K (1 - x) ≠ 1 then
          Real.log (Ideal.absNorm (NumberField.FinitePlace.equivHeightOneSpectrum v).asIdeal : ℝ)
        else 0) =
      (fun v : NumberField.FinitePlace K =>
        if v ∈ abcFinSupport x hx0 hx1 then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        else 0) := by
    ext v
    rw [NumberField.FinitePlace.equivHeightOneSpectrum_apply]
    have hiff :
        (v.maximalIdeal.valuation K x ≠ 1 ∨ v.maximalIdeal.valuation K (1 - x) ≠ 1) ↔
          v ∈ abcFinSupport x hx0 hx1 := by
      rw [mem_abcFinSupport_iff hx0 hx1 v, ne_eq, ne_eq,
        heightOneSpectrum_valuation_eq_one_iff v.maximalIdeal x,
        heightOneSpectrum_valuation_eq_one_iff v.maximalIdeal (1 - x),
        NumberField.FinitePlace.mk_maximalIdeal]
    by_cases hv : v ∈ abcFinSupport x hx0 hx1
    · have h1 := hiff.mpr hv
      simp only [hv, h1, ↓reduceIte]
    · have hnot : ¬ (v.maximalIdeal.valuation K x ≠ 1 ∨ v.maximalIdeal.valuation K (1 - x) ≠ 1) :=
        fun h => hv (hiff.mp h)
      simp only [hv, hnot, ↓reduceIte]
  rw [hterm, finsum_eq_sum_of_support_subset _ (s := abcFinSupport x hx0 hx1)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    simp only [hv, ↓reduceIte]
  · intro v hv
    rw [Function.mem_support] at hv
    by_contra hnot
    have hnot' : v ∉ abcFinSupport x hx0 hx1 := fun hm => hnot (Finset.mem_coe.mpr hm)
    simp only [hnot', ↓reduceIte] at hv
    exact hv rfl

lemma logarithmicRadical_nonneg {K : Type*} [Field K] [NumberField K] (x : K) :
    0 ≤ logarithmicRadical x := by
  unfold logarithmicRadical
  refine div_nonneg (finsum_nonneg fun v => ?_) (finrank_rat_cast_pos K).le
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  · exact le_rfl

/-! ### Projective `abc` Involution `y = x / (x - 1)` -/

/-- The `S₃`-involution `y = x / (x - 1)` mapping places where `|x| > 1` to places where `y` is a
unit close to `1` (`y - 1 = (x - 1)⁻¹`), while preserving `logarithmicRadical` identically and
shifting `Height.logHeight₁` by at most `[K : ℚ] * log 2`. -/
noncomputable def abcInvolution {K : Type*} [Field K] (x : K) : K :=
  x / (x - 1)

lemma abcInvolution_ne_zero {K : Type*} [Field K] {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    abcInvolution x ≠ 0 :=
  div_ne_zero hx0 (sub_ne_zero.mpr hx1)

lemma abcInvolution_sub_one {K : Type*} [Field K] {x : K} (hx1 : x ≠ 1) :
    abcInvolution x - 1 = (x - 1)⁻¹ := by
  unfold abcInvolution
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  field_simp [hsub]
  ring

lemma one_sub_abcInvolution {K : Type*} [Field K] {x : K} (hx1 : x ≠ 1) :
    1 - abcInvolution x = (1 - x)⁻¹ := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  unfold abcInvolution
  field_simp [hsub, h1x]
  ring

lemma abcInvolution_ne_one {K : Type*} [Field K] {x : K} (hx1 : x ≠ 1) :
    abcInvolution x ≠ 1 := by
  intro h
  have hsub : abcInvolution x - 1 = 0 := sub_eq_zero.mpr h
  rw [abcInvolution_sub_one hx1] at hsub
  exact inv_ne_zero (sub_ne_zero.mpr hx1) hsub

lemma abcInvolution_involutive {K : Type*} [Field K] {x : K} (hx1 : x ≠ 1) :
    abcInvolution (abcInvolution x) = x := by
  have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hy1 : abcInvolution x - 1 ≠ 0 := sub_ne_zero.mpr (abcInvolution_ne_one hx1)
  unfold abcInvolution at *
  field_simp [hsub, hy1]
  ring

lemma abcFinSupport_abcInvolution_eq {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    abcFinSupport (abcInvolution x) (abcInvolution_ne_zero hx0 hx1) (abcInvolution_ne_one hx1) =
      abcFinSupport x hx0 hx1 := by
  ext v
  rw [mem_abcFinSupport_iff, mem_abcFinSupport_iff]
  have h1y : v (1 - abcInvolution x) = (v (1 - x))⁻¹ := by
    rw [one_sub_abcInvolution hx1, map_inv₀]
  have hy : v (abcInvolution x) = v x * (v (1 - x))⁻¹ := by
    unfold abcInvolution
    rw [map_div₀, ← map_neg_eq_map v (x - 1), neg_sub, div_eq_mul_inv]
  rw [h1y, hy]
  constructor <;> intro h
  · by_contra hnot
    rw [not_or, Decidable.not_not, Decidable.not_not] at hnot
    rcases h with h | h
    · apply h
      rw [hnot.1, hnot.2, inv_one, mul_one]
    · apply h
      rw [hnot.2, inv_one]
  · by_contra hnot
    rw [not_or, Decidable.not_not, Decidable.not_not] at hnot
    have hv1x : v (1 - x) = 1 := inv_eq_one.mp hnot.2
    have hvx : v x = 1 := by
      have := hnot.1
      rwa [hv1x, inv_one, mul_one] at this
    rcases h with h | h
    · exact h hvx
    · exact h hv1x

/-- `logarithmicRadical` is identically invariant under `abcInvolution`. -/
lemma logarithmicRadical_abcInvolution {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    logarithmicRadical (abcInvolution x) = logarithmicRadical x := by
  have hn := (finrank_rat_cast_pos K).ne'
  apply mul_left_cancel₀ hn
  rw [finrank_mul_logarithmicRadical_eq (abcInvolution_ne_zero hx0 hx1) (abcInvolution_ne_one hx1),
    finrank_mul_logarithmicRadical_eq hx0 hx1, abcFinSupport_abcInvolution_eq hx0 hx1]

/-- `abcInvolution x` equals `(1 - x⁻¹)⁻¹` for `x ≠ 0`, `x ≠ 1`. -/
lemma abcInvolution_eq_inv_one_sub_inv {K : Type*} [Field K] {x : K} (hx0 : x ≠ 0) :
    abcInvolution x = (1 - x⁻¹)⁻¹ := by
  unfold abcInvolution
  field_simp [hx0]

lemma logHeight₁_abcInvolution_le {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) :
    Height.logHeight₁ (abcInvolution x) ≤
      Height.logHeight₁ x + (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  rw [abcInvolution_eq_inv_one_sub_inv hx0, Height.logHeight₁_inv]
  have h := Height.logHeight₁_sub_le (1 : K) (x⁻¹)
  rw [Height.logHeight₁_one, Height.logHeight₁_inv, NumberField.totalWeight_eq_finrank] at h
  linarith

lemma logHeight₁_le_abcInvolution_add {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Height.logHeight₁ x ≤
      Height.logHeight₁ (abcInvolution x) + (Module.finrank ℚ K : ℝ) * Real.log 2 := by
  have h := logHeight₁_abcInvolution_le (abcInvolution_ne_zero hx0 hx1)
  rwa [abcInvolution_involutive hx1] at h

/-! ### Elementary Dedekind Prime-Ideal Count Bound -/

/-- Pairwise coprime ideals containing a fixed ideal `I` have product containing `I`. -/
lemma ideal_le_finset_prod_of_pairwise_coprime {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Ideal R) (I : Ideal R)
    (hcop : Set.Pairwise (s : Set ι) fun i j => IsCoprime (f i) (f j))
    (hle : ∀ i ∈ s, I ≤ f i) :
    I ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact le_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : Set.Pairwise (s : Set ι) fun i j => IsCoprime (f i) (f j) :=
      hcop.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hcop_a : IsCoprime (f a) (∏ i ∈ s, f i) := by
      refine IsCoprime.prod_right fun i hi => ?_
      refine hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) ?_
      intro heq
      exact ha (heq ▸ hi)
    rw [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hcop_a)]
    exact le_inf (hle a (Finset.mem_insert_self a s))
      (ih hcop_s fun i hi => hle i (Finset.mem_insert_of_mem hi))

/-- At most `[K : ℚ]` distinct finite places of `K` can have absolute norm divisible by a given
rational prime `p`. -/
lemma card_finitePlaces_dvd_absNorm_le {K : Type*} [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) {p : ℕ} (hp : p.Prime)
    (hS : ∀ v ∈ S, p ∣ Ideal.absNorm v.maximalIdeal.asIdeal) :
    S.card ≤ Module.finrank ℚ K := by
  have hmem : ∀ v ∈ S, (p : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
    intro v hv
    obtain ⟨q, k, _hk_pos, hq_mem, hq_prime, hnorm⟩ :=
      Ideal.exists_prime_and_absNorm_eq_pow v.maximalIdeal.asIdeal
    have hp_dvd : p ∣ q ^ k := hnorm ▸ hS v hv
    have hpq : p = q := ((Nat.Prime.dvd_iff_eq hq_prime hp.ne_one).mp
      (hp.dvd_of_dvd_pow hp_dvd)).symm
    subst hpq
    exact hq_mem
  have hcop :
      Set.Pairwise (S : Set (NumberField.FinitePlace K)) fun v₁ v₂ =>
        IsCoprime v₁.maximalIdeal.asIdeal v₂.maximalIdeal.asIdeal := by
    intro v₁ _ v₂ _ hne
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne v₁.maximalIdeal.isMaximal v₂.maximalIdeal.isMaximal ?_
    intro heq
    exact hne (NumberField.FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr heq))
  have hspan_le_prod :
      Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ S, v.maximalIdeal.asIdeal :=
    ideal_le_finset_prod_of_pairwise_coprime S (fun v => v.maximalIdeal.asIdeal)
      (Ideal.span {(p : 𝓞 K)}) hcop fun v hv =>
        (Ideal.span_singleton_le_iff_mem v.maximalIdeal.asIdeal).mpr (hmem v hv)
  have hdvd :
      Ideal.absNorm (∏ v ∈ S, v.maximalIdeal.asIdeal) ∣
        Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hspan_le_prod
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, map_prod] at hdvd
  have hpos : 0 < p ^ Module.finrank ℚ K := pow_pos hp.pos _
  have hprod_le : ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal ≤ p ^ Module.finrank ℚ K :=
    Nat.le_of_dvd hpos hdvd
  have hpow_le : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun v hv => ?_
    exact Nat.le_of_dvd
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      (hS v hv)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hpow_le.trans hprod_le)

/-- Elementary inequality `Real.log w ≤ Real.sqrt w` for `1 ≤ w`. -/
lemma log_le_sqrt_of_one_le {w : ℝ} (hw : 1 ≤ w) : Real.log w ≤ Real.sqrt w := by
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos_of_pos (zero_lt_one.trans_le hw)
  have h2 : Real.log w = 2 * Real.log (Real.sqrt w) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (zero_lt_one.trans_le hw)]
    ring
  have hu : 0 < Real.sqrt w / 2 := by positivity
  have h3 : Real.log (Real.sqrt w / 2) ≤ Real.sqrt w / 2 - 1 := Real.log_le_sub_one_of_pos hu
  rw [Real.log_div hsqrt_pos.ne' (by norm_num)] at h3
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have hexp := Real.add_one_lt_exp (one_ne_zero)
    linarith
  linarith

/-- Elementary prime-ideal count bound without PNT or Stirling: if a finite set `S` of finite
places of `K` satisfies `∑_{v ∈ S} log N(v) ≤ [K : ℚ] * W̃` with `16 ≤ W̃`, then
`#S ≤ 3 * [K : ℚ] * W̃ / log W̃`. -/
lemma card_finset_finitePlace_le {K : Type*} [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) {W_tilde : ℝ} (hW : 16 ≤ W_tilde)
    (hsum : ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * W_tilde) :
    (S.card : ℝ) ≤ 3 * (Module.finrank ℚ K : ℝ) * W_tilde / Real.log W_tilde := by
  set M : ℕ := ⌊Real.sqrt W_tilde⌋₊
  let S_small := S.filter fun v => Ideal.absNorm v.maximalIdeal.asIdeal ≤ M
  let S_large := S.filter fun v => ¬ (Ideal.absNorm v.maximalIdeal.asIdeal ≤ M)
  have hcard_split : S.card = S_small.card + S_large.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- 1. Bound S_small.card ≤ n_K * M by fibering over v ↦ (absNorm v).minFac ∈ Icc 1 M
  have hsmall_le : S_small.card ≤ Module.finrank ℚ K * M := by
    let f : NumberField.FinitePlace K → ℕ := fun v => (Ideal.absNorm v.maximalIdeal.asIdeal).minFac
    have hf_mem : ∀ v ∈ S_small, f v ∈ Finset.Icc 1 M := by
      intro v hv
      have hv_le : Ideal.absNorm v.maximalIdeal.asIdeal ≤ M := (Finset.mem_filter.mp hv).2
      have hgt : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
        NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      refine Finset.mem_Icc.mpr ⟨(Nat.minFac_pos _), ?_⟩
      exact (Nat.minFac_le (zero_lt_one.trans hgt)).trans hv_le
    rw [Finset.card_eq_sum_card_fiberwise hf_mem]
    calc
      ∑ p ∈ Finset.Icc 1 M, ({v ∈ S_small | f v = p}).card
        ≤ ∑ _p ∈ Finset.Icc 1 M, Module.finrank ℚ K := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hne : ({v ∈ S_small | f v = p}).Nonempty
          · obtain ⟨v₀, hv₀⟩ := hne
            have hp_eq : f v₀ = p := (Finset.mem_filter.mp hv₀).2
            have hgt : 1 < Ideal.absNorm v₀.maximalIdeal.asIdeal :=
              NumberField.HeightOneSpectrum.one_lt_absNorm v₀.maximalIdeal
            have hp_prime : p.Prime := hp_eq ▸ Nat.minFac_prime hgt.ne'
            exact card_finitePlaces_dvd_absNorm_le _ hp_prime fun v hv => by
              have hfv : f v = p := (Finset.mem_filter.mp hv).2
              rw [← hfv]
              exact Nat.minFac_dvd _
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
      _ = M * Module.finrank ℚ K := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      _ = Module.finrank ℚ K * M := mul_comm _ _
  -- 2. Bound S_large.card * (log W_tilde / 2) ≤ n_K * W_tilde
  have hlogW_pos : 0 < Real.log W_tilde := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt W_tilde := Real.sqrt_pos_of_pos (by linarith)
  have hlarge_le : (S_large.card : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) * W_tilde / Real.log W_tilde := by
    rw [le_div_iff₀ hlogW_pos]
    have hpt : ∀ v ∈ S_large, Real.log W_tilde / 2 ≤
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      intro v hv
      have hnot : M < Ideal.absNorm v.maximalIdeal.asIdeal :=
        Nat.lt_of_not_ge (Finset.mem_filter.mp hv).2
      have hsqrt_lt : Real.sqrt W_tilde < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        (Nat.lt_floor_add_one (Real.sqrt W_tilde)).trans_le (by exact_mod_cast hnot)
      have hlog_lt := Real.log_lt_log hsqrt_pos hsqrt_lt
      have hlog_sqrt : Real.log (Real.sqrt W_tilde) = Real.log W_tilde / 2 := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]
        ring
      linarith
    have hsum_large :
        (S_large.card : ℝ) * (Real.log W_tilde / 2) ≤
          ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      calc
        (S_large.card : ℝ) * (Real.log W_tilde / 2)
          = ∑ _v ∈ S_large, (Real.log W_tilde / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S_large, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
              Finset.sum_le_sum hpt
        _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => ?_
              exact Real.log_nonneg (by
                exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    linarith
  -- 3. Combine S_small and S_large using M ≤ sqrt W_tilde ≤ W_tilde / log W_tilde
  have hM_le : (M : ℝ) ≤ W_tilde / Real.log W_tilde := by
    have h1 : (M : ℝ) ≤ Real.sqrt W_tilde := Nat.floor_le hsqrt_pos.le
    have h2 : Real.sqrt W_tilde ≤ W_tilde / Real.log W_tilde := by
      rw [le_div_iff₀ hlogW_pos]
      have h3 : Real.log W_tilde ≤ Real.sqrt W_tilde := log_le_sqrt_of_one_le (by linarith)
      have hmul := mul_le_mul_of_nonneg_left h3 hsqrt_pos.le
      rwa [Real.mul_self_sqrt (by linarith)] at hmul
    exact h1.trans h2
  have hsmall_real :
      (S_small.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * W_tilde / Real.log W_tilde := by
    have h1 : (S_small.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (M : ℝ) := by
      exact_mod_cast hsmall_le
    have h2 : (Module.finrank ℚ K : ℝ) * (M : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * (W_tilde / Real.log W_tilde) :=
      mul_le_mul_of_nonneg_left hM_le (finrank_rat_cast_pos K).le
    simpa [mul_div_assoc] using h1.trans h2
  have hrhs_split :
      3 * (Module.finrank ℚ K : ℝ) * W_tilde / Real.log W_tilde =
        (Module.finrank ℚ K : ℝ) * W_tilde / Real.log W_tilde +
          2 * (Module.finrank ℚ K : ℝ) * W_tilde / Real.log W_tilde := by
    ring
  rw [hcard_split, Nat.cast_add, hrhs_split]
  exact add_le_add hsmall_real hlarge_le


/-! ## Section 2: Unit-Balanced Principal Generators & `z̃ = y ^ M_K` Decomposition -/

/-- Torsion cardinality `w_K = #(Units.torsion K)` of the roots of unity in `𝓞 K`. -/
noncomputable def torsionCard (K : Type*) [Field K] [NumberField K] : ℕ :=
  @Fintype.card (NumberField.Units.torsion K) (Fintype.ofFinite _)

lemma torsionCard_pos (K : Type*) [Field K] [NumberField K] :
    0 < torsionCard K := by
  unfold torsionCard
  let _ : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  exact Fintype.card_pos

/-- Canonical exponent `M_K = classNumber K * torsionCard K` killing both ideal classes and
roots of unity in `K`. -/
noncomputable def fieldExponent (K : Type*) [Field K] [NumberField K] : ℕ :=
  NumberField.classNumber K * torsionCard K

lemma fieldExponent_pos (K : Type*) [Field K] [NumberField K] :
    0 < fieldExponent K :=
  mul_pos (NumberField.classNumber_pos K) (torsionCard_pos K)

/-- For every finite place `v` of `K`, `v.maximalIdeal.asIdeal ^ classNumber K` is principal,
generated by some nonzero `π₀ : 𝓞 K`. -/
lemma exists_principal_pow_classNumber {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    ∃ π₀ : 𝓞 K, π₀ ≠ 0 ∧
      Ideal.span {π₀} = v.maximalIdeal.asIdeal ^ NumberField.classNumber K := by
  set h_K := NumberField.classNumber K
  have hP_ne : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have hpow_ne : v.maximalIdeal.asIdeal ^ h_K ≠ ⊥ := pow_ne_zero h_K hP_ne
  have hP_nzd : v.maximalIdeal.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hP_ne
  have hpow_nzd : v.maximalIdeal.asIdeal ^ h_K ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hpow_ne
  have hmk :
      ClassGroup.mk0 ⟨v.maximalIdeal.asIdeal ^ h_K, hpow_nzd⟩ = 1 := by
    have hsub :
        (⟨v.maximalIdeal.asIdeal ^ h_K, hpow_nzd⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
          (⟨v.maximalIdeal.asIdeal, hP_nzd⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ h_K := by
      ext
      rfl
    rw [hsub, map_pow]
    exact pow_card_eq_one
  have hprinc : (v.maximalIdeal.asIdeal ^ h_K).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff hpow_nzd).mp hmk
  refine ⟨Submodule.IsPrincipal.generator (v.maximalIdeal.asIdeal ^ h_K), ?_,
    Ideal.span_singleton_generator (v.maximalIdeal.asIdeal ^ h_K)⟩
  intro hzero
  apply hpow_ne
  rw [← Ideal.span_singleton_generator (v.maximalIdeal.asIdeal ^ h_K), hzero]
  exact Submodule.span_singleton_eq_bot.mpr rfl

/-- Exact finite-place valuations of any `π : 𝓞 K` generating `v.maximalIdeal ^ h_K`:
`v' (π : K) = 1` for `v' ≠ v`, and `v (π : K) = ((absNorm v) ^ h_K)⁻¹`. -/
lemma finitePlace_apply_of_span_eq_pow {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {π : 𝓞 K}
    (hspan : Ideal.span {π} = v.maximalIdeal.asIdeal ^ NumberField.classNumber K) :
    π ≠ 0 ∧
    (∀ v' : NumberField.FinitePlace K, v' ≠ v → v' (π : K) = 1) ∧
    v (π : K) =
      (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ NumberField.classNumber K)⁻¹ := by
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hpow_ne : v.maximalIdeal.asIdeal ^ NumberField.classNumber K ≠ ⊥ :=
      pow_ne_zero _ v.maximalIdeal.ne_bot
    rw [← hspan, h0] at hpow_ne
    exact hpow_ne (Submodule.span_singleton_eq_bot.mpr rfl)
  have hother : ∀ v' : NumberField.FinitePlace K, v' ≠ v → v' (π : K) = 1 := by
    intro v' hv'
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.FinitePlace.norm_eq_one_iff_notMem]
    intro hmem
    have hle_pow : v.maximalIdeal.asIdeal ^ NumberField.classNumber K ≤ v'.maximalIdeal.asIdeal := by
      rw [← hspan, Ideal.span_singleton_le_iff_mem]
      exact hmem
    have hle : v.maximalIdeal.asIdeal ≤ v'.maximalIdeal.asIdeal := by
      intro a ha
      exact v'.maximalIdeal.isPrime.mem_of_pow_mem (NumberField.classNumber K)
        (hle_pow (Ideal.pow_mem_pow ha _))
    have heq : v.maximalIdeal.asIdeal = v'.maximalIdeal.asIdeal :=
      Ideal.IsMaximal.eq_of_le v.maximalIdeal.isMaximal v'.maximalIdeal.isPrime.ne_top hle
    exact hv' (NumberField.FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr heq)).symm
  have hunit_ne : (fun (_ : Unit) => π) ≠ 0 := by
    intro h0
    exact hπ_ne (congr_fun h0 ())
  have hprod := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := K) hunit_ne
  have hrange : Set.range (fun (_ : Unit) => π) = {π} := Set.range_const
  have hsup : ∀ u : NumberField.FinitePlace K, (⨆ (_ : Unit), u (π : K)) = u (π : K) :=
    fun u => ciSup_const
  simp_rw [hrange, hsup, hspan, map_pow, Nat.cast_pow] at hprod
  have hfinprod : (∏ᶠ u : NumberField.FinitePlace K, u (π : K)) = v (π : K) :=
    finprod_eq_single _ v fun u hu => hother u hu
  rw [hfinprod] at hprod
  have hnorm_pos :
      (0 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ NumberField.classNumber K :=
    pow_pos (by exact_mod_cast
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))) _
  have hv_eq :
      v (π : K) =
        (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ NumberField.classNumber K)⁻¹ := by
    apply mul_left_cancel₀ hnorm_pos.ne'
    rw [hprod, mul_inv_cancel₀ hnorm_pos.ne']
  exact ⟨hπ_ne, hother, hv_eq⟩

/-- Field-dependent archimedean unit-balancing constant `C_unit(K) ≥ 0`. -/
noncomputable def unitBalanceConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  let b_u := NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)
  ((Module.finrank ℚ K : ℝ) + 1) ^ 2 *
    ∑ i : Fin (NumberField.Units.rank K),
      ∑ w : {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
        |b_u i w|

lemma unitBalanceConstant_nonneg (K : Type*) [Field K] [NumberField K] :
    0 ≤ unitBalanceConstant K := by
  unfold unitBalanceConstant
  positivity

/-- Every finite place `v` of `K` admits a unit-balanced principal generator `π_v ∈ 𝓞 K \ {0}`
of `v.maximalIdeal ^ classNumber K` with
`Height.logHeight₁ (π_v : K) ≤ classNumber K * log N(v) + unitBalanceConstant K`. -/
lemma exists_unit_balanced_generator {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    ∃ π : 𝓞 K,
      π ≠ 0 ∧
      Ideal.span {π} = v.maximalIdeal.asIdeal ^ NumberField.classNumber K ∧
      (∀ v' : NumberField.FinitePlace K, v' ≠ v → v' (π : K) = 1) ∧
      v (π : K) =
        (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ NumberField.classNumber K)⁻¹ ∧
      Height.logHeight₁ (π : K) ≤
        (NumberField.classNumber K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
          unitBalanceConstant K := by
  obtain ⟨π₀, hπ₀_ne, hspan₀⟩ := exists_principal_pow_classNumber v
  set h_K := NumberField.classNumber K
  set n_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n_K := finrank_rat_cast_pos K
  set logN : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let L₀ : NumberField.Units.dirichletUnitTheorem.logSpace K :=
    fun w => (w.val.mult : ℝ) * (Real.log (w.val (π₀ : K)) - (h_K : ℝ) * logN / n_K)
  let b_u := NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)
  let c : Fin (NumberField.Units.rank K) → ℤ := fun i => ⌊b_u.repr L₀ i + 1 / 2⌋
  let u_bal : (𝓞 K)ˣ := ∏ i : Fin (NumberField.Units.rank K),
    (NumberField.Units.fundSystem K i) ^ (-c i)
  let π : 𝓞 K := (u_bal : 𝓞 K) * π₀
  have hspan : Ideal.span {π} = v.maximalIdeal.asIdeal ^ h_K := by
    dsimp only [π]
    rw [Ideal.span_singleton_mul_left_unit (Units.isUnit u_bal) π₀, hspan₀]
  obtain ⟨hπ_ne, hother, hv_eq⟩ := finitePlace_apply_of_span_eq_pow v hspan
  have hπ_coe_ne : (π : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hπ_ne
  have hπ₀_coe_ne : (π₀ : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hπ₀_ne
  set S_basis : ℝ :=
    ∑ i : Fin (NumberField.Units.rank K),
      ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, |b_u i w|
  have hS_nn : 0 ≤ S_basis :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ => abs_nonneg _
  let unitToK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hunitToK_coe : ∀ u : (𝓞 K)ˣ, ((unitToK u : Kˣ) : K) = ((u : 𝓞 K) : K) :=
    fun _ => (NumberField.RingOfIntegers.coe_eq_algebraMap _).symm
  have hw_ne_bound :
      ∀ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
        |(w.val.mult : ℝ) * Real.log (w.val (π : K)) -
            (w.val.mult : ℝ) * ((h_K : ℝ) * logN / n_K)| ≤ S_basis := by
    intro w
    have hu_coe : ((u_bal : 𝓞 K) : K) =
        ∏ i : Fin (NumberField.Units.rank K),
          ((NumberField.Units.fundSystem K i : 𝓞 K) : K) ^ (-c i) := by
      rw [← hunitToK_coe u_bal]
      dsimp only [u_bal]
      rw [map_prod, Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow, Units.val_zpow_eq_zpow_val, hunitToK_coe]
    have hπ_apply :
        w.val (π : K) = w.val ((u_bal : 𝓞 K) : K) * w.val (π₀ : K) := by
      dsimp only [π]
      push_cast
      exact map_mul w.val _ _
    have hu_pos : 0 < w.val ((u_bal : 𝓞 K) : K) :=
      NumberField.InfinitePlace.pos_iff.mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u_bal))
    have hπ₀_pos : 0 < w.val (π₀ : K) :=
      NumberField.InfinitePlace.pos_iff.mpr hπ₀_coe_ne
    have hlog_u :
        (w.val.mult : ℝ) * Real.log (w.val ((u_bal : 𝓞 K) : K)) =
          -∑ i : Fin (NumberField.Units.rank K), (c i : ℝ) * (b_u i w) := by
      rw [hu_coe, map_prod, Real.log_prod fun i _ => by
        rw [map_zpow₀]
        exact zpow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr
          (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero _))).ne']
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zpow₀, Real.log_zpow]
      have hb : b_u i w =
          (w.val.mult : ℝ) * Real.log (w.val ((NumberField.Units.fundSystem K i : 𝓞 K) : K)) := by
        dsimp only [b_u]
        rw [NumberField.Units.basisOfIsMaxRank_apply,
          NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
      push_cast
      rw [hb]
      ring
    have hL_repr : L₀ w = ∑ i : Fin (NumberField.Units.rank K), (b_u.repr L₀ i) * (b_u i w) := by
      have hsum := (b_u.sum_repr L₀).symm
      have hw_eval := congr_fun hsum w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hw_eval
      exact hw_eval
    have hdiff :
        (w.val.mult : ℝ) * Real.log (w.val (π : K)) -
            (w.val.mult : ℝ) * ((h_K : ℝ) * logN / n_K) =
          ∑ i : Fin (NumberField.Units.rank K), ((b_u.repr L₀ i) - (c i : ℝ)) * (b_u i w) := by
      rw [hπ_apply, Real.log_mul hu_pos.ne' hπ₀_pos.ne']
      have h1 : (w.val.mult : ℝ) * (Real.log (w.val ((u_bal : 𝓞 K) : K)) +
          Real.log (w.val (π₀ : K))) - (w.val.mult : ℝ) * ((h_K : ℝ) * logN / n_K) =
          (w.val.mult : ℝ) * Real.log (w.val ((u_bal : 𝓞 K) : K)) + L₀ w := by
        dsimp only [L₀]
        ring
      rw [h1, hlog_u, hL_repr, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiff]
    calc
      |∑ i : Fin (NumberField.Units.rank K), ((b_u.repr L₀ i) - (c i : ℝ)) * (b_u i w)|
        ≤ ∑ i : Fin (NumberField.Units.rank K), |((b_u.repr L₀ i) - (c i : ℝ)) * (b_u i w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (NumberField.Units.rank K), 1 * |b_u i w| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp only [c]
          rw [abs_le]
          have hfl1 := Int.floor_le (b_u.repr L₀ i + 1 / 2)
          have hfl2 := (Int.lt_floor_add_one (b_u.repr L₀ i + 1 / 2)).le
          constructor <;> linarith
      _ ≤ S_basis := by
          dsimp only [S_basis]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [one_mul]
          exact Finset.single_le_sum (fun w' _ => abs_nonneg (b_u i w')) (Finset.mem_univ w)
  have hpf_log :
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w (π : K)) =
        (h_K : ℝ) * logN := by
    have hpf := NumberField.prod_abs_eq_one hπ_coe_ne
    have hfin_eq :
        (∏ᶠ u : NumberField.FinitePlace K, u (π : K)) =
          (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K)⁻¹ := by
      rw [finprod_eq_single _ v fun u hu => hother u hu, hv_eq]
    rw [hfin_eq] at hpf
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast
        (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    have hpow_pos :
        (0 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K := pow_pos hN_pos h_K
    have harch_eq :
        (∏ w : NumberField.InfinitePlace K, w (π : K) ^ w.mult) =
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K := by
      have hmul :
          (∏ w : NumberField.InfinitePlace K, w (π : K) ^ w.mult) *
            (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K)⁻¹ *
            (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K) =
          1 * (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K) :=
        congrArg (· * (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h_K)) hpf
      rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one, one_mul] at hmul
      exact hmul
    have hlog_eq := congrArg Real.log harch_eq
    rw [Real.log_prod fun w _ =>
      (pow_pos (NumberField.InfinitePlace.pos_iff.mpr hπ_coe_ne) _).ne',
      Real.log_pow] at hlog_eq
    simpa [Real.log_pow, logN] using hlog_eq
  let Δ : NumberField.InfinitePlace K → ℝ :=
    fun w => (w.mult : ℝ) * Real.log (w (π : K)) - (w.mult : ℝ) * ((h_K : ℝ) * logN / n_K)
  have hsum_Δ : ∑ w : NumberField.InfinitePlace K, Δ w = 0 := by
    dsimp only [Δ]
    rw [Finset.sum_sub_distrib, hpf_log, ← Finset.sum_mul,
      ← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
    have hcancel : n_K * ((h_K : ℝ) * logN / n_K) = (h_K : ℝ) * logN :=
      mul_div_cancel₀ _ hn_pos.ne'
    dsimp only [n_K] at hcancel ⊢
    linarith
  have hcard_inf : (Fintype.card (NumberField.InfinitePlace K) : ℝ) ≤ n_K + 1 := by
    have h2 : Fintype.card (NumberField.InfinitePlace K) ≤ Module.finrank ℚ K := by
      calc
        Fintype.card (NumberField.InfinitePlace K)
          = ∑ _u : NumberField.InfinitePlace K, 1 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ ≤ ∑ u : NumberField.InfinitePlace K, u.mult :=
              Finset.sum_le_sum fun u _ => NumberField.InfinitePlace.mult_pos
        _ = Module.finrank ℚ K := NumberField.InfinitePlace.sum_mult_eq
    have h3 : (Fintype.card (NumberField.InfinitePlace K) : ℝ) ≤ n_K := by
      dsimp only [n_K]
      exact_mod_cast h2
    linarith
  have hw_all_bound :
      ∀ w : NumberField.InfinitePlace K, |Δ w| ≤ (n_K + 1) * S_basis := by
    intro w
    by_cases hw : w = w₀
    · rw [hw]
      have hsplit := Fintype.sum_eq_add_sum_subtype_ne Δ w₀
      have hΔ0 : Δ w₀ = -∑ u : {u : NumberField.InfinitePlace K // u ≠ w₀}, Δ u.val := by
        linarith
      rw [hΔ0, abs_neg]
      have hcard_le :
          (Fintype.card {u : NumberField.InfinitePlace K // u ≠ w₀} : ℝ) ≤ n_K + 1 := by
        have h1 : (Fintype.card {u : NumberField.InfinitePlace K // u ≠ w₀} : ℝ) ≤
            (Fintype.card (NumberField.InfinitePlace K) : ℝ) := by
          exact_mod_cast Fintype.card_subtype_le _
        exact h1.trans hcard_inf
      calc
        |∑ u : {u : NumberField.InfinitePlace K // u ≠ w₀}, Δ u.val|
          ≤ ∑ u : {u : NumberField.InfinitePlace K // u ≠ w₀}, |Δ u.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : {u : NumberField.InfinitePlace K // u ≠ w₀}, S_basis :=
            Finset.sum_le_sum fun u _ => hw_ne_bound u
        _ = (Fintype.card {u : NumberField.InfinitePlace K // u ≠ w₀} : ℝ) * S_basis := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (n_K + 1) * S_basis := mul_le_mul_of_nonneg_right hcard_le hS_nn
    · have h1 := hw_ne_bound ⟨w, hw⟩
      have h2 : 1 * S_basis ≤ (n_K + 1) * S_basis :=
        mul_le_mul_of_nonneg_right (by linarith) hS_nn
      linarith
  have hfin_posLog : (∑ᶠ u : NumberField.FinitePlace K, Real.posLog (u (π : K))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg u (π : K))]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K u.maximalIdeal π
  have hheight :
      Height.logHeight₁ (π : K) ≤ (h_K : ℝ) * logN + unitBalanceConstant K := by
    rw [NumberField.logHeight₁_eq, hfin_posLog, add_zero]
    have hpt : ∀ w : NumberField.InfinitePlace K,
        (w.mult : ℝ) * Real.posLog (w (π : K)) ≤
          (w.mult : ℝ) * ((h_K : ℝ) * logN / n_K) + (n_K + 1) * S_basis := by
      intro w
      have hlogN_nn : 0 ≤ logN := Real.log_nonneg (by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      rw [Real.posLog_apply, mul_max_of_nonneg _ _ (Nat.cast_nonneg w.mult), mul_zero]
      refine max_le ?_ ?_
      · positivity
      · have habs := (abs_le.mp (hw_all_bound w)).2
        dsimp only [Δ] at habs
        linarith
    calc
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (π : K))
        ≤ ∑ w : NumberField.InfinitePlace K,
            ((w.mult : ℝ) * ((h_K : ℝ) * logN / n_K) + (n_K + 1) * S_basis) :=
          Finset.sum_le_sum fun w _ => hpt w
      _ = (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) * ((h_K : ℝ) * logN / n_K) +
            (Fintype.card (NumberField.InfinitePlace K) : ℝ) * ((n_K + 1) * S_basis) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ = (h_K : ℝ) * logN +
            (Fintype.card (NumberField.InfinitePlace K) : ℝ) * ((n_K + 1) * S_basis) := by
          rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
          have hcancel : n_K * ((h_K : ℝ) * logN / n_K) = (h_K : ℝ) * logN :=
            mul_div_cancel₀ _ hn_pos.ne'
          dsimp only [n_K] at hcancel ⊢
          rw [hcancel]
      _ ≤ (h_K : ℝ) * logN + unitBalanceConstant K := by
          have hmul :
              (Fintype.card (NumberField.InfinitePlace K) : ℝ) * ((n_K + 1) * S_basis) ≤
                (n_K + 1) * ((n_K + 1) * S_basis) :=
            mul_le_mul_of_nonneg_right hcard_inf (by positivity)
          have hdef : unitBalanceConstant K = (n_K + 1) ^ 2 * S_basis := rfl
          rw [hdef]
          linarith
  exact ⟨π, hπ_ne, hspan, hother, hv_eq, hheight⟩


/-- Chosen unit-balanced principal generator `π_v ∈ 𝓞 K \ {0}` of
`v.maximalIdeal.asIdeal ^ classNumber K`. -/
noncomputable def balancedGen {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) : 𝓞 K :=
  (exists_unit_balanced_generator v).choose

lemma balancedGen_ne_zero {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) : balancedGen v ≠ 0 :=
  (exists_unit_balanced_generator v).choose_spec.1

lemma balancedGen_span {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    Ideal.span {balancedGen v} = v.maximalIdeal.asIdeal ^ NumberField.classNumber K :=
  (exists_unit_balanced_generator v).choose_spec.2.1

lemma balancedGen_other {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {v' : NumberField.FinitePlace K} (hv' : v' ≠ v) :
    v' (balancedGen v : K) = 1 :=
  (exists_unit_balanced_generator v).choose_spec.2.2.1 v' hv'

lemma balancedGen_self {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    v (balancedGen v : K) =
      (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ NumberField.classNumber K)⁻¹ :=
  (exists_unit_balanced_generator v).choose_spec.2.2.2.1

lemma balancedGen_logHeight₁_le {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    Height.logHeight₁ (balancedGen v : K) ≤
      (NumberField.classNumber K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
        unitBalanceConstant K :=
  (exists_unit_balanced_generator v).choose_spec.2.2.2.2

/-- Product of principal ideals `Ideal.span {f i}` equals `Ideal.span {∏ i, f i}`. -/
lemma finset_prod_span_singleton {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, Ideal.span {f i}) = Ideal.span {∏ i ∈ s, f i} := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Ideal.span_singleton_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Ideal.span_singleton_mul_span_singleton]

/-- Every nonzero `a : 𝓞 K` satisfies
`a ^ classNumber K = u_a * ∏ v ∈ S, (balancedGen v) ^ (multiplicity v (span {a}))`
for some unit `u_a : (𝓞 K)ˣ`, whenever `S` contains all finite places with `v a ≠ 1`. -/
lemma exists_unit_mul_balancedGen_pow {K : Type*} [Field K] [NumberField K]
    {a : 𝓞 K} (ha : a ≠ 0) (S : Finset (NumberField.FinitePlace K))
    (hS : ∀ v : NumberField.FinitePlace K, v (a : K) ≠ 1 → v ∈ S) :
    ∃ u_a : (𝓞 K)ˣ,
      a ^ NumberField.classNumber K =
        (u_a : 𝓞 K) *
          ∏ v ∈ S, (balancedGen v) ^
            (multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})) := by
  have hspan_ne : Ideal.span {a} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp ha
  have hfact := NumberField.FinitePlace.finprod_finitePlace_pow_multiplicity (K := K) hspan_ne
  have hsupp_sub :
      Function.mulSupport
          (fun v : NumberField.FinitePlace K =>
            v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})) ⊆
        (S : Set (NumberField.FinitePlace K)) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    have hm_ne : multiplicity v.maximalIdeal.asIdeal (Ideal.span {a}) ≠ 0 := by
      intro hm0
      apply hv
      rw [hm0, pow_zero]
    refine Finset.mem_coe.mpr (hS v ?_)
    intro hva1
    have hmul1 := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v ha
    rw [hva1, one_mul] at hmul1
    have hgt : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
      NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hpow_gt : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal) ^
        (multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})) :=
      Nat.one_lt_pow hm_ne hgt
    have hcast : (1 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
        (multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})) := by
      exact_mod_cast hpow_gt
    linarith
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_sub] at hfact
  set h_K := NumberField.classNumber K
  have hpow_eq :
      (∏ x ∈ S, x.maximalIdeal.asIdeal ^
        multiplicity x.maximalIdeal.asIdeal (Ideal.span {a})) ^ h_K =
      (Ideal.span {a}) ^ h_K :=
    congrArg (· ^ h_K) hfact
  rw [← Finset.prod_pow, Ideal.span_singleton_pow] at hpow_eq
  have hprod_span :
      (∏ x ∈ S,
          (x.maximalIdeal.asIdeal ^
            multiplicity x.maximalIdeal.asIdeal (Ideal.span {a})) ^ h_K) =
        Ideal.span {∏ x ∈ S, (balancedGen x) ^
          multiplicity x.maximalIdeal.asIdeal (Ideal.span {a})} := by
    calc
      (∏ x ∈ S,
          (x.maximalIdeal.asIdeal ^
            multiplicity x.maximalIdeal.asIdeal (Ideal.span {a})) ^ h_K)
        = ∏ x ∈ S,
            (x.maximalIdeal.asIdeal ^ h_K) ^
              multiplicity x.maximalIdeal.asIdeal (Ideal.span {a}) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            rw [← pow_mul, mul_comm, pow_mul]
      _ = ∏ x ∈ S,
            Ideal.span {(balancedGen x) ^
              multiplicity x.maximalIdeal.asIdeal (Ideal.span {a})} := by
            refine Finset.prod_congr rfl fun x _ => ?_
            rw [← balancedGen_span x, Ideal.span_singleton_pow]
      _ = Ideal.span {∏ x ∈ S, (balancedGen x) ^
            multiplicity x.maximalIdeal.asIdeal (Ideal.span {a})} :=
            finset_prod_span_singleton S _
  rw [hprod_span] at hpow_eq
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hpow_eq
  exact ⟨u, by rw [← hu, mul_comm]⟩

/-- Field-dependent constant bounding fundamental-unit coordinates in terms of
`Height.logHeight₁`. -/
noncomputable def unitCoordConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let b_u := NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)
  let e_std := Pi.basisFun ℝ {w : NumberField.InfinitePlace K // w ≠ w₀}
  1 + 2 * ∑ t : Fin (NumberField.Units.rank K),
    ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
      |b_u.repr (e_std w) t|

lemma one_le_unitCoordConstant (K : Type*) [Field K] [NumberField K] :
    1 ≤ unitCoordConstant K := by
  unfold unitCoordConstant
  have hnn : 0 ≤ 2 * ∑ t : Fin (NumberField.Units.rank K),
      ∑ w : {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
        |(NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)).repr
          (Pi.basisFun ℝ _ w) t| := by
    positivity
  linarith

/-- Every unit `u : (𝓞 K)ˣ` written as `u = ζ * ∏ t, (fundSystem K t) ^ (c t)` with
`ζ ∈ Units.torsion K` satisfies `|(c t : ℝ)| ≤ unitCoordConstant K * Height.logHeight₁ (u : K)`. -/
lemma unit_repr_coord_abs_le {K : Type*} [Field K] [NumberField K]
    {u ζ : (𝓞 K)ˣ} {c : Fin (NumberField.Units.rank K) → ℤ}
    (hζ : ζ ∈ NumberField.Units.torsion K)
    (hu : u = ζ * ∏ t : Fin (NumberField.Units.rank K),
      (NumberField.Units.fundSystem K t) ^ (c t))
    (t : Fin (NumberField.Units.rank K)) :
    |(c t : ℝ)| ≤ unitCoordConstant K * Height.logHeight₁ ((u : 𝓞 K) : K) := by
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let b_u := NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)
  let e_std := Pi.basisFun ℝ {w : NumberField.InfinitePlace K // w ≠ w₀}
  let L_u := NumberField.Units.logEmbedding K (Additive.ofMul u)
  -- Show L_u = ∑ i, (c i : ℝ) • b_u i
  have hLu_eq : L_u = ∑ i : Fin (NumberField.Units.rank K), (c i : ℝ) • b_u i := by
    ext w
    dsimp only [L_u]
    have hζ0 : NumberField.Units.logEmbedding K (Additive.ofMul ζ) = 0 :=
      (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mpr hζ
    have hadd : Additive.ofMul u =
        Additive.ofMul ζ +
          Additive.ofMul (∏ i : Fin (NumberField.Units.rank K),
            (NumberField.Units.fundSystem K i) ^ (c i)) := by
      rw [hu, ofMul_mul]
    rw [hadd, map_add, hζ0, zero_add]
    let unitToK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    have hunitToK_coe : ∀ v : (𝓞 K)ˣ, ((unitToK v : Kˣ) : K) = ((v : 𝓞 K) : K) :=
      fun _ => (NumberField.RingOfIntegers.coe_eq_algebraMap _).symm
    rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
    have hprod_coe :
        (((∏ i : Fin (NumberField.Units.rank K),
            (NumberField.Units.fundSystem K i) ^ (c i) : (𝓞 K)ˣ) : 𝓞 K) : K) =
          ∏ i : Fin (NumberField.Units.rank K),
            ((NumberField.Units.fundSystem K i : 𝓞 K) : K) ^ (c i) := by
      rw [← hunitToK_coe, map_prod, Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow, Units.val_zpow_eq_zpow_val, hunitToK_coe]
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, hprod_coe, map_prod,
      Real.log_prod fun i _ => by
        rw [map_zpow₀]
        exact zpow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr
          (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero _))).ne']
    rw [Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_zpow₀, Real.log_zpow]
    have hb : b_u i w =
        (w.val.mult : ℝ) * Real.log (w.val ((NumberField.Units.fundSystem K i : 𝓞 K) : K)) := by
      dsimp only [b_u]
      rw [NumberField.Units.basisOfIsMaxRank_apply,
        NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [hb]
    ring
  have hct_eq : (c t : ℝ) = b_u.repr L_u t := by
    rw [hLu_eq, b_u.repr_sum_self]
  -- Expand L_u in e_std
  have hLu_std : L_u = ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, (L_u w) • e_std w := by
    simpa [e_std] using (e_std.sum_repr L_u).symm
  have hrepr_std :
      b_u.repr L_u t =
        ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
          (L_u w) * (b_u.repr (e_std w) t) := by
    conv_lhs => rw [hLu_std]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  -- Bound |L_u w| ≤ 2 * Height.logHeight₁ (u : K)
  have hLu_bound :
      ∀ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
        |L_u w| ≤ 2 * Height.logHeight₁ ((u : 𝓞 K) : K) := by
    intro w
    dsimp only [L_u]
    rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg w.val.mult), Real.abs_log_eq_posLog_add_posLog_inv, mul_add]
    have hu_inv : (w.val ((u : 𝓞 K) : K))⁻¹ = w.val (((u : 𝓞 K) : K)⁻¹) := (map_inv₀ w.val _).symm
    rw [hu_inv]
    have hle1 : (w.val.mult : ℝ) * Real.posLog (w.val ((u : 𝓞 K) : K)) ≤
        Height.logHeight₁ ((u : 𝓞 K) : K) := by
      rw [NumberField.logHeight₁_eq]
      have hfin_nn : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v ((u : 𝓞 K) : K)) :=
        finsum_nonneg fun _ => Real.posLog_nonneg
      have harch_le :
          (w.val.mult : ℝ) * Real.posLog (w.val ((u : 𝓞 K) : K)) ≤
            ∑ w' : NumberField.InfinitePlace K,
              (w'.mult : ℝ) * Real.posLog (w' ((u : 𝓞 K) : K)) :=
        Finset.single_le_sum
          (f := fun w' : NumberField.InfinitePlace K =>
            (w'.mult : ℝ) * Real.posLog (w' ((u : 𝓞 K) : K)))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg w'.mult) Real.posLog_nonneg)
          (Finset.mem_univ w.val)
      linarith
    have hle2 : (w.val.mult : ℝ) * Real.posLog (w.val (((u : 𝓞 K) : K)⁻¹)) ≤
        Height.logHeight₁ ((u : 𝓞 K) : K) := by
      rw [← Height.logHeight₁_inv]
      rw [NumberField.logHeight₁_eq]
      have hfin_nn : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v (((u : 𝓞 K) : K)⁻¹)) :=
        finsum_nonneg fun _ => Real.posLog_nonneg
      have harch_le :
          (w.val.mult : ℝ) * Real.posLog (w.val (((u : 𝓞 K) : K)⁻¹)) ≤
            ∑ w' : NumberField.InfinitePlace K,
              (w'.mult : ℝ) * Real.posLog (w' (((u : 𝓞 K) : K)⁻¹)) :=
        Finset.single_le_sum
          (f := fun w' : NumberField.InfinitePlace K =>
            (w'.mult : ℝ) * Real.posLog (w' (((u : 𝓞 K) : K)⁻¹)))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg w'.mult) Real.posLog_nonneg)
          (Finset.mem_univ w.val)
      linarith
    linarith
  rw [hct_eq, hrepr_std]
  have hH_nn : 0 ≤ Height.logHeight₁ ((u : 𝓞 K) : K) := Height.zero_le_logHeight₁ _
  calc
    |∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
        (L_u w) * (b_u.repr (e_std w) t)|
      ≤ ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
          |(L_u w) * (b_u.repr (e_std w) t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀},
          (2 * Height.logHeight₁ ((u : 𝓞 K) : K)) * |b_u.repr (e_std w) t| := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hLu_bound w) (abs_nonneg _)
    _ = (2 * ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, |b_u.repr (e_std w) t|) *
          Height.logHeight₁ ((u : 𝓞 K) : K) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ unitCoordConstant K * Height.logHeight₁ ((u : 𝓞 K) : K) := by
        refine mul_le_mul_of_nonneg_right ?_ hH_nn
        have hsingle :
            ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, |b_u.repr (e_std w) t| ≤
              ∑ t' : Fin (NumberField.Units.rank K),
                ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, |b_u.repr (e_std w) t'| :=
          Finset.single_le_sum
            (f := fun t' : Fin (NumberField.Units.rank K) =>
              ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, |b_u.repr (e_std w) t'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ t)
        have hdef : unitCoordConstant K =
            1 + 2 * ∑ t' : Fin (NumberField.Units.rank K),
              ∑ w : {w : NumberField.InfinitePlace K // w ≠ w₀}, |b_u.repr (e_std w) t'| := rfl
        rw [hdef]
        linarith


/-- Every root of unity `ζ ∈ NumberField.Units.torsion K` satisfies `ζ ^ torsionCard K = 1`. -/
lemma torsion_pow_torsionCard_eq_one {K : Type*} [Field K] [NumberField K]
    {ζ : (𝓞 K)ˣ} (hζ : ζ ∈ NumberField.Units.torsion K) :
    ζ ^ torsionCard K = 1 := by
  unfold torsionCard
  let _ : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  have hsub : (⟨ζ, hζ⟩ : NumberField.Units.torsion K) ^
      Fintype.card (NumberField.Units.torsion K) = 1 := pow_card_eq_one
  exact congrArg Subtype.val hsub

/-- Field-dependent radical-side constant `C_genW(K) ≥ 1` bounding both generator count and
generator height sum. -/
noncomputable def genConstantW (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 + 4 * (Module.finrank ℚ K : ℝ) +
    (NumberField.classNumber K : ℝ) * (Module.finrank ℚ K : ℝ) +
    3 * (Module.finrank ℚ K : ℝ) * unitBalanceConstant K +
    ∑ t : Fin (NumberField.Units.rank K),
      Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)

lemma one_le_genConstantW (K : Type*) [Field K] [NumberField K] :
    1 ≤ genConstantW K := by
  unfold genConstantW
  have h1 : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
  have h2 : 0 ≤ ∑ t : Fin (NumberField.Units.rank K),
      Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) :=
    Finset.sum_nonneg fun t _ => Height.zero_le_logHeight₁ _
  have h3 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_rat_cast_pos K).le
  have h4 : (0 : ℝ) ≤ (NumberField.classNumber K : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Field-dependent height-side constant `C_genH(K) ≥ 1` bounding weighted generator height sum
and maximum generator exponent `A`. -/
noncomputable def genConstantH (K : Type*) [Field K] [NumberField K] : ℝ :=
  let h_K : ℝ := (NumberField.classNumber K : ℝ)
  let w_K : ℝ := (torsionCard K : ℝ)
  let c_u : ℝ := 3 * h_K + 2 * unitBalanceConstant K / Real.log 2
  1 + w_K * (2 * h_K + 2 * unitBalanceConstant K / Real.log 2 + 2 / Real.log 2) +
    w_K * unitCoordConstant K * c_u *
      (1 + (NumberField.Units.rank K : ℝ) +
        ∑ t : Fin (NumberField.Units.rank K),
          Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K))

lemma one_le_genConstantH (K : Type*) [Field K] [NumberField K] :
    1 ≤ genConstantH K := by
  unfold genConstantH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hub : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
  have huc : 0 ≤ unitCoordConstant K := zero_le_one.trans (one_le_unitCoordConstant K)
  have hfund : 0 ≤ ∑ t : Fin (NumberField.Units.rank K),
      Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) :=
    Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
  have h1 : 0 ≤ (torsionCard K : ℝ) *
      (2 * (NumberField.classNumber K : ℝ) +
        2 * unitBalanceConstant K / Real.log 2 + 2 / Real.log 2) := by
    positivity
  have h2 : 0 ≤ (torsionCard K : ℝ) * unitCoordConstant K *
      (3 * (NumberField.classNumber K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
      (1 + (NumberField.Units.rank K : ℝ) +
        ∑ t : Fin (NumberField.Units.rank K),
          Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) := by
    positivity
  linarith

/-- Full unit-balanced algebraic-integer generator decomposition of
`z_tilde = (abcInvolution x) ^ fieldExponent K` over an arbitrary number field `K`. -/
theorem exists_generator_decomposition {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hz1 : (abcInvolution x) ^ fieldExponent K ≠ 1)
    {W_tilde : ℝ} (hW : 16 ≤ W_tilde) (hW_rad : logarithmicRadical x ≤ W_tilde) :
    let y : K := abcInvolution x
    let z_tilde : K := y ^ fieldExponent K
    ∃ (r_gen : ℕ) (g : Fin r_gen → 𝓞 K) (e : Fin r_gen → ℤ) (A : ℕ),
      0 < r_gen ∧
      0 < A ∧
      (∀ ℓ : Fin r_gen, g ℓ ≠ 0) ∧
      z_tilde = (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) ∧
      (∀ v : NumberField.FinitePlace K, (1 : ℝ) < v x →
        ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1) ∧
      (r_gen : ℝ) ≤ genConstantW K * W_tilde / Real.log W_tilde ∧
      (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤ genConstantW K * W_tilde ∧
      (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤
        genConstantH K * Height.logHeight₁ y ∧
      (∀ ℓ : Fin r_gen, (e ℓ).natAbs ≤ A) ∧
      (fieldExponent K : ℝ) * Height.logHeight₁ y ≤
        (A : ℝ) * (genConstantW K * W_tilde) ∧
      (A : ℝ) ≤ genConstantH K * Height.logHeight₁ y := by
  intro y z_tilde
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  have hy1 : y ≠ 1 := abcInvolution_ne_one hx1
  -- Write y = a / b with a, b : 𝓞 K, a ≠ 0, b ≠ 0
  obtain ⟨a, b, hb_mem, hy_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hy_div : y = (a : K) / (b : K) := by
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hy_eq.symm
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hy0
    rw [hy_div, ha0]
    simp
  have ha_coe_ne : (a : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha_ne
  have hb_coe_ne : (b : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hb_ne
  -- Finite support S_ab of a and b, and active valuation subset P_y = {v ∈ S_ab | ord_v ≠ 0}
  let S_ab : Finset (NumberField.FinitePlace K) :=
    ((NumberField.FinitePlace.hasFiniteMulSupport_int ha_ne).union
      (NumberField.FinitePlace.hasFiniteMulSupport_int hb_ne)).toFinset
  let m_a : NumberField.FinitePlace K → ℕ :=
    fun v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})
  let m_b : NumberField.FinitePlace K → ℕ :=
    fun v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {b})
  let ord_y : NumberField.FinitePlace K → ℤ := fun v => (m_a v : ℤ) - (m_b v : ℤ)
  let P_y : Finset (NumberField.FinitePlace K) := S_ab.filter fun v => ord_y v ≠ 0
  -- Valuation formula v y = (N(v) : ℝ) ^ (-ord_y v) for ALL finite places v
  have hvy_eq : ∀ v : NumberField.FinitePlace K,
      v y = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-ord_y v) := by
    intro v
    have hma := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v ha_ne
    have hmb := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v hb_ne
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast
        (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    have hva : v (a : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_a v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_a v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_a v)).ne']
      exact hma
    have hvb : v (b : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_b v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_b v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_b v)).ne']
      exact hmb
    rw [hy_div, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
    congr 1
    dsimp only [ord_y]
    omega
  -- Every v ∈ P_y has v y ≠ 1, hence lies in abcFinSupport x hx0 hx1
  have hPy_sub : P_y ⊆ abcFinSupport x hx0 hx1 := by
    intro v hv
    have hord_ne : ord_y v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hvy_ne : v y ≠ 1 := by
      rw [hvy_eq v]
      intro h1
      have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      have hz0 := (zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp h1
      exact hord_ne (neg_eq_zero.mp hz0)
    rw [← abcFinSupport_abcInvolution_eq hx0 hx1, mem_abcFinSupport_iff]
    exact Or.inl hvy_ne
  -- If 1 < v x, then v (x - 1) = v x, so v y = 1 and v ∉ P_y
  have hvx_gt_one_not_mem : ∀ v : NumberField.FinitePlace K, (1 : ℝ) < v x → v ∉ P_y := by
    intro v hvx hm
    have hord_ne : ord_y v ≠ 0 := (Finset.mem_filter.mp hm).2
    have hv1 : v (1 : K) = 1 := map_one v
    have hle1 : v x ≤ max (v (x - 1)) (v (1 : K)) := by
      have h := NumberField.FinitePlace.add_le v (x - 1) 1
      rwa [sub_add_cancel] at h
    rw [hv1] at hle1
    have hvx_le : v x ≤ v (x - 1) := by
      rcases le_max_iff.mp hle1 with h | h
      · exact h
      · linarith
    have hvsub_le : v (x - 1) ≤ v x := by
      have h := NumberField.FinitePlace.add_le v x (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvx.le).le
    have hveq : v (x - 1) = v x := le_antisymm hvsub_le hvx_le
    have hvy1 : v y = 1 := by
      dsimp only [y, abcInvolution]
      rw [map_div₀, hveq, div_self (zero_lt_one.trans hvx).ne']
    rw [hvy_eq v] at hvy1
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hz0 := (zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp hvy1
    exact hord_ne (neg_eq_zero.mp hz0)
  -- Factor a ^ h_K and b ^ h_K using exists_unit_mul_balancedGen_pow
  set h_K := NumberField.classNumber K
  set w_K := torsionCard K
  have hS_a : ∀ v : NumberField.FinitePlace K, v (a : K) ≠ 1 → v ∈ S_ab := by
    intro v hva
    dsimp only [S_ab]
    rw [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport]
    exact Or.inl hva
  have hS_b : ∀ v : NumberField.FinitePlace K, v (b : K) ≠ 1 → v ∈ S_ab := by
    intro v hvb
    dsimp only [S_ab]
    rw [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport]
    exact Or.inr hvb
  obtain ⟨u_a, hua⟩ := exists_unit_mul_balancedGen_pow ha_ne S_ab hS_a
  obtain ⟨u_b, hub⟩ := exists_unit_mul_balancedGen_pow hb_ne S_ab hS_b
  let u_y : (𝓞 K)ˣ := u_a * u_b⁻¹
  have hy_pow_hK :
      y ^ h_K = ((u_y : 𝓞 K) : K) *
        ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v) := by
    rw [hy_div, div_pow]
    have ha_cast : ((a : K)) ^ h_K =
        ((u_a : 𝓞 K) : K) * ∏ v ∈ S_ab, ((balancedGen v : 𝓞 K) : K) ^ (m_a v) := by
      have hc := congrArg (algebraMap (𝓞 K) K) hua
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hc
      push_cast at hc
      exact hc
    have hb_cast : ((b : K)) ^ h_K =
        ((u_b : 𝓞 K) : K) * ∏ v ∈ S_ab, ((balancedGen v : 𝓞 K) : K) ^ (m_b v) := by
      have hc := congrArg (algebraMap (𝓞 K) K) hub
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hc
      push_cast at hc
      exact hc
    rw [ha_cast, hb_cast]
    have hub_coe : ((u_y : 𝓞 K) : K) = ((u_a : 𝓞 K) : K) / ((u_b : 𝓞 K) : K) := by
      have h1 : (u_y : 𝓞 K) * (u_b : 𝓞 K) = (u_a : 𝓞 K) := by
        dsimp only [u_y]
        rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
      have h2 := congrArg (fun r : 𝓞 K => (r : K)) h1
      push_cast at h2
      have hub_ne : ((u_b : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u_b)
      exact eq_div_of_mul_eq hub_ne h2
    rw [hub_coe, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    have hprod_S :
        (∏ v ∈ S_ab, (((balancedGen v : 𝓞 K) : K) ^ (m_a v) /
          ((balancedGen v : 𝓞 K) : K) ^ (m_b v))) =
        ∏ v ∈ S_ab, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      have hbg_ne : ((balancedGen v : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (balancedGen_ne_zero v)
      rw [← zpow_natCast ((balancedGen v : 𝓞 K) : K) (m_a v),
        ← zpow_natCast ((balancedGen v : 𝓞 K) : K) (m_b v),
        ← zpow_sub₀ hbg_ne]
    rw [hprod_S]
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun v hvS hvP => ?_
    have hord0 : ord_y v = 0 := by
      by_contra hne
      exact hvP (Finset.mem_filter.mpr ⟨hvS, hne⟩)
    rw [hord0, zpow_zero]
  -- Decompose u_y in fundSystem K and raise to w_K = torsionCard K
  obtain ⟨⟨ζ_sub, c⟩, hu_y_eq⟩ := (NumberField.Units.exist_unique_eq_mul_prod K u_y).exists
  dsimp only at hu_y_eq
  have huy_pow_wK :
      (((u_y ^ w_K : (𝓞 K)ˣ) : 𝓞 K) : K) =
        ∏ t : Fin (NumberField.Units.rank K),
          ((NumberField.Units.fundSystem K t : 𝓞 K) : K) ^ ((w_K : ℤ) * c t) := by
    have h1 : u_y ^ w_K =
        (∏ t : Fin (NumberField.Units.rank K),
          (NumberField.Units.fundSystem K t) ^ (c t)) ^ w_K := by
      rw [hu_y_eq, mul_pow, torsion_pow_torsionCard_eq_one ζ_sub.prop, one_mul]
    let unitToK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    have hunitToK_coe : ∀ v : (𝓞 K)ˣ, ((unitToK v : Kˣ) : K) = ((v : 𝓞 K) : K) :=
      fun _ => (NumberField.RingOfIntegers.coe_eq_algebraMap _).symm
    rw [h1, ← hunitToK_coe, map_pow, map_prod, ← Finset.prod_pow, Units.coe_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (c t),
      Units.val_zpow_eq_zpow_val, hunitToK_coe]
  have hz_tilde_prod :
      z_tilde =
        (∏ t : Fin (NumberField.Units.rank K),
          ((NumberField.Units.fundSystem K t : 𝓞 K) : K) ^ ((w_K : ℤ) * c t)) *
        (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ ((w_K : ℤ) * ord_y v)) := by
    have hexp : z_tilde = (y ^ h_K) ^ w_K := by
      dsimp only [z_tilde, fieldExponent, h_K, w_K]
      rw [pow_mul]
    have huy_cast : (((u_y : 𝓞 K) : K)) ^ w_K = (((u_y ^ w_K : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [Units.val_pow_eq_pow_val]
      push_cast
      rfl
    rw [hexp, hy_pow_hK, mul_pow, huy_cast, huy_pow_wK, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm (ord_y v)]

  -- Package generators over Fin r_gen via Fintype.equivFin
  let ι := Fin (NumberField.Units.rank K) ⊕ {v : NumberField.FinitePlace K // v ∈ P_y}
  let equiv_fin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set r_gen : ℕ := Fintype.card ι
  let g₀ : ι → 𝓞 K :=
    Sum.elim (fun t => (NumberField.Units.fundSystem K t : 𝓞 K)) (fun v => balancedGen v.val)
  let e₀ : ι → ℤ :=
    Sum.elim (fun t => (w_K : ℤ) * c t) (fun v => (w_K : ℤ) * ord_y v.val)
  let g : Fin r_gen → 𝓞 K := g₀ ∘ equiv_fin.symm
  let e : Fin r_gen → ℤ := e₀ ∘ equiv_fin.symm
  have hz_prod :
      z_tilde = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ) := by
    have hcomp :
        (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) =
          ∏ idx : ι, ((g₀ idx : 𝓞 K) : K) ^ (e₀ idx) := by
      dsimp only [g, e, Function.comp_def]
      exact equiv_fin.symm.prod_comp (fun idx : ι => ((g₀ idx : 𝓞 K) : K) ^ (e₀ idx))
    rw [hcomp, Fintype.prod_sum_type]
    dsimp only [g₀, e₀, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_coe_sort P_y (fun v => ((balancedGen v : 𝓞 K) : K) ^ ((w_K : ℤ) * ord_y v))]
    exact hz_tilde_prod
  have hr_pos : 0 < r_gen := by
    by_contra h0
    have hr0 : r_gen = 0 := Nat.eq_zero_of_not_pos h0
    have h1 : z_tilde = 1 := by
      rw [hz_prod]
      have hempty : IsEmpty (Fin r_gen) := hr0 ▸ Fin.isEmpty
      exact Finset.prod_of_isEmpty _
    exact hz1 h1
  have huniv_ne : (Finset.univ : Finset (Fin r_gen)).Nonempty := by
    have _ : Nonempty (Fin r_gen) := Fin.pos_iff_nonempty.mp hr_pos
    exact Finset.univ_nonempty
  let A : ℕ := Finset.sup' Finset.univ huniv_ne fun ℓ => (e ℓ).natAbs
  have hA_ge : ∀ ℓ : Fin r_gen, (e ℓ).natAbs ≤ A :=
    fun ℓ => Finset.le_sup' (fun i : Fin r_gen => (e i).natAbs) (Finset.mem_univ ℓ)
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := Nat.eq_zero_of_not_pos h0
    have hall0 : ∀ ℓ : Fin r_gen, e ℓ = 0 := by
      intro ℓ
      have hle := hA_ge ℓ
      rw [hA0] at hle
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have h1 : z_tilde = 1 := by
      rw [hz_prod]
      refine Finset.prod_eq_one fun ℓ _ => ?_
      rw [hall0 ℓ, zpow_zero]
    exact hz1 h1
  have hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0 := by
    intro ℓ
    dsimp only [g, Function.comp_def]
    rcases equiv_fin.symm ℓ with t | v
    · exact Units.ne_zero _
    · exact balancedGen_ne_zero v.val
  have hg_unit_at_vx :
      ∀ v : NumberField.FinitePlace K, (1 : ℝ) < v x →
        ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1 := by
    intro v hvx ℓ
    dsimp only [g, Function.comp_def]
    rcases equiv_fin.symm ℓ with t | v'
    · dsimp only [g₀, Sum.elim_inl]
      set u := NumberField.Units.fundSystem K t
      have hle1 : v ((u : 𝓞 K) : K) ≤ 1 := by
        rw [← NumberField.FinitePlace.norm_embedding_eq,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (u : 𝓞 K)
      have hle2 : v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := by
        rw [← NumberField.FinitePlace.norm_embedding_eq,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
      have hmul1 : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        rw [← map_mul]
        have h1 : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast
          exact Units.mul_inv u
        rw [h1, map_one]
      have hge1 : 1 ≤ v ((u : 𝓞 K) : K) := by
        have hm := mul_le_mul_of_nonneg_left hle2 (apply_nonneg v ((u : 𝓞 K) : K))
        linarith
      exact le_antisymm hle1 hge1
    · dsimp only [g₀, Sum.elim_inr]
      have hv_not : v ∉ P_y := hvx_gt_one_not_mem v hvx
      have hne : v ≠ v'.val := fun heq => hv_not (heq ▸ v'.prop)
      exact balancedGen_other v'.val hne
  -- Radical and cardinality bounds
  set n_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n_K := finrank_rat_cast_pos K
  have hlogW_ge1 : 1 ≤ Real.log W_tilde := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have h := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_left hhalf hpos
      linarith
    have hexp1 : Real.exp 1 < 4 := by
      have heq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      rw [heq]
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hlogW_pos : 0 < Real.log W_tilde := zero_lt_one.trans_le hlogW_ge1
  have hW_div_log_ge1 : 1 ≤ W_tilde / Real.log W_tilde := by
    rw [one_le_div hlogW_pos]
    have h1 : Real.log W_tilde ≤ Real.sqrt W_tilde := log_le_sqrt_of_one_le (by linarith)
    have h2 : Real.sqrt W_tilde ≤ W_tilde := by
      have hsq : Real.sqrt W_tilde * 1 ≤ Real.sqrt W_tilde * Real.sqrt W_tilde := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      rwa [mul_one, Real.mul_self_sqrt (by linarith)] at hsq
    exact h1.trans h2
  have hsum_abc_le :
      ∑ v ∈ abcFinSupport x hx0 hx1, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
        n_K * W_tilde := by
    rw [← finrank_mul_logarithmicRadical_eq hx0 hx1]
    exact mul_le_mul_of_nonneg_left hW_rad hn_pos.le
  have hPy_card_le : (P_y.card : ℝ) ≤ 3 * n_K * W_tilde / Real.log W_tilde := by
    have h1 : (P_y.card : ℝ) ≤ ((abcFinSupport x hx0 hx1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hPy_sub
    exact h1.trans (card_finset_finitePlace_le (abcFinSupport x hx0 hx1) hW hsum_abc_le)
  have hrank_le : (NumberField.Units.rank K : ℝ) ≤ n_K := by
    have h1 : NumberField.Units.rank K ≤ Fintype.card (NumberField.InfinitePlace K) :=
      Nat.sub_le _ _
    have h2 : Fintype.card (NumberField.InfinitePlace K) ≤ Module.finrank ℚ K := by
      calc
        Fintype.card (NumberField.InfinitePlace K)
          = ∑ _u : NumberField.InfinitePlace K, 1 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ ≤ ∑ u : NumberField.InfinitePlace K, u.mult :=
              Finset.sum_le_sum fun u _ => NumberField.InfinitePlace.mult_pos
        _ = Module.finrank ℚ K := NumberField.InfinitePlace.sum_mult_eq
    dsimp only [n_K]
    exact_mod_cast h1.trans h2
  have hr_gen_bound : (r_gen : ℝ) ≤ genConstantW K * W_tilde / Real.log W_tilde := by
    have hr_eq : r_gen = NumberField.Units.rank K + P_y.card := by
      dsimp only [r_gen, ι]
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    rw [hr_eq, Nat.cast_add]
    have hrank_div : (NumberField.Units.rank K : ℝ) ≤ n_K * (W_tilde / Real.log W_tilde) :=
      hrank_le.trans (le_mul_of_one_le_right hn_pos.le hW_div_log_ge1)
    have h4 : 4 * n_K ≤ genConstantW K := by
      unfold genConstantW
      have hub : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
      have hfund : 0 ≤ ∑ t : Fin (NumberField.Units.rank K),
          Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      have hhK : (0 : ℝ) ≤ (NumberField.classNumber K : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul4 : 4 * n_K * (W_tilde / Real.log W_tilde) ≤
        genConstantW K * (W_tilde / Real.log W_tilde) :=
      mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hW_div_log_ge1)
    linarith [show n_K * (W_tilde / Real.log W_tilde) + 3 * n_K * W_tilde / Real.log W_tilde =
      4 * n_K * (W_tilde / Real.log W_tilde) by ring,
      show genConstantW K * (W_tilde / Real.log W_tilde) =
        genConstantW K * W_tilde / Real.log W_tilde by ring]
  -- Sum of generator heights ≤ genConstantW K * W_tilde
  have hPy_logN_le :
      ∑ v ∈ P_y, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ n_K * W_tilde := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hPy_sub fun v _ _ => ?_).trans hsum_abc_le
    exact Real.log_nonneg (by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  have hsum_g_le :
      (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤ genConstantW K * W_tilde := by
    have hcomp :
        (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) =
          ∑ idx : ι, Height.logHeight₁ ((g₀ idx : 𝓞 K) : K) := by
      dsimp only [g, Function.comp_def]
      exact equiv_fin.symm.sum_comp (fun idx : ι => Height.logHeight₁ ((g₀ idx : 𝓞 K) : K))
    rw [hcomp, Fintype.sum_sum_type]
    dsimp only [g₀, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort P_y (fun v => Height.logHeight₁ ((balancedGen v : 𝓞 K) : K))]
    have hPy_h_le :
        (∑ v ∈ P_y, Height.logHeight₁ ((balancedGen v : 𝓞 K) : K)) ≤
          (h_K : ℝ) * (n_K * W_tilde) + 3 * n_K * W_tilde * unitBalanceConstant K := by
      calc
        ∑ v ∈ P_y, Height.logHeight₁ ((balancedGen v : 𝓞 K) : K)
          ≤ ∑ v ∈ P_y, ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
              unitBalanceConstant K) :=
            Finset.sum_le_sum fun v _ => balancedGen_logHeight₁_le v
        _ = (h_K : ℝ) * (∑ v ∈ P_y, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              (P_y.card : ℝ) * unitBalanceConstant K := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (h_K : ℝ) * (n_K * W_tilde) +
              (3 * n_K * W_tilde / Real.log W_tilde) * unitBalanceConstant K := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left hPy_logN_le (Nat.cast_nonneg h_K))
              (mul_le_mul_of_nonneg_right hPy_card_le (unitBalanceConstant_nonneg K))
        _ ≤ (h_K : ℝ) * (n_K * W_tilde) + 3 * n_K * W_tilde * unitBalanceConstant K := by
            have hdiv : 3 * n_K * W_tilde / Real.log W_tilde ≤ 3 * n_K * W_tilde :=
              div_le_self (by positivity) hlogW_ge1
            have hmul := mul_le_mul_of_nonneg_right hdiv (unitBalanceConstant_nonneg K)
            linarith
    set S_fund : ℝ := ∑ t : Fin (NumberField.Units.rank K),
      Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)
    have hS_fund_nn : 0 ≤ S_fund := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    have hfund_le : S_fund ≤ S_fund * W_tilde :=
      le_mul_of_one_le_right hS_fund_nn (by linarith)
    have hgen_def :
        genConstantW K * W_tilde =
          (1 + 4 * n_K) * W_tilde + (h_K : ℝ) * (n_K * W_tilde) +
            3 * n_K * W_tilde * unitBalanceConstant K + S_fund * W_tilde := by
      unfold genConstantW
      dsimp only [h_K, n_K, S_fund]
      ring
    rw [hgen_def]
    have hpos_extra : 0 ≤ (1 + 4 * n_K) * W_tilde := by positivity
    linarith
  -- Bound ∑_{v ∈ P_y} |ord_y v| * log N(v) ≤ 2 * Height.logHeight₁ y
  have hsum_posLog_fin :
      ∀ {z : K} (hz : z ≠ 0),
        (∑ v ∈ P_y, Real.posLog (v z)) ≤ Height.logHeight₁ z := by
    intro z hz
    rw [NumberField.logHeight₁_eq]
    have harch_nn : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg w.mult) Real.posLog_nonneg
    let U := P_y ∪ (NumberField.FinitePlace.hasFiniteMulSupport hz).toFinset
    have hfin_eq :
        (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v z)) =
          ∑ v ∈ U, Real.posLog (v z) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      have hv1 : v z ≠ 1 := by
        intro h1
        apply hv
        rw [h1, Real.posLog_eq_zero_iff]
        norm_num
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr hv1))
    rw [hfin_eq]
    have hsub : (∑ v ∈ P_y, Real.posLog (v z)) ≤ ∑ v ∈ U, Real.posLog (v z) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => Real.posLog_nonneg
    linarith
  have hord_logN_sum :
      (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        2 * Height.logHeight₁ y := by
    have hpt : ∀ v ∈ P_y,
        ((ord_y v).natAbs : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          Real.posLog (v y) + Real.posLog (v (y⁻¹)) := by
      intro v _
      have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg hN_gt1.le
      have hlog_vy : Real.log (v y) =
          -(ord_y v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [hvy_eq v, Real.log_zpow, Int.cast_neg]
      have habs_vy :
          |Real.log (v y)| =
            ((ord_y v).natAbs : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [hlog_vy, abs_mul, abs_neg, Nat.cast_natAbs, Int.cast_abs,
          abs_of_nonneg hlogN_nn]
      rw [← habs_vy, Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have h1 := hsum_posLog_fin hy0
    have h2 := hsum_posLog_fin (inv_ne_zero hy0)
    rw [Height.logHeight₁_inv] at h2
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hord_sum :
      (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) ≤ (2 / Real.log 2) * Height.logHeight₁ y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    calc
      (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) * Real.log 2
        = ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) * Real.log 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine Real.log_le_log zero_lt_two ?_
          have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal :=
            NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
          exact_mod_cast h2
      _ ≤ 2 * Height.logHeight₁ y := hord_logN_sum
  -- Bound Height.logHeight₁ ((u_y : 𝓞 K) : K)
  have huy_height_le :
      Height.logHeight₁ ((u_y : 𝓞 K) : K) ≤
        (3 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) * Height.logHeight₁ y := by
    have huy_eq :
        ((u_y : 𝓞 K) : K) =
          y ^ h_K * ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v) := by
      have hprod_ne : (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
        exact zpow_ne_zero _
          (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (balancedGen_ne_zero v))
      have hinv :
          (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v)) *
            (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun v _ => ?_
        have hbg_ne : ((balancedGen v : 𝓞 K) : K) ≠ 0 :=
          NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (balancedGen_ne_zero v)
        rw [← zpow_add₀ hbg_ne, add_neg_cancel, zpow_zero]
      calc
        ((u_y : 𝓞 K) : K)
          = ((u_y : 𝓞 K) : K) *
              ((∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v)) *
                (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v))) := by
              rw [hinv, mul_one]
        _ = (((u_y : 𝓞 K) : K) *
              (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v))) *
              (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) := by ring
        _ = y ^ h_K * ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v) := by
              rw [← hy_pow_hK]
    rw [huy_eq]
    calc
      Height.logHeight₁ (y ^ h_K * ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v))
        ≤ Height.logHeight₁ (y ^ h_K) +
            Height.logHeight₁ (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ (h_K : ℝ) * Height.logHeight₁ y +
            ∑ v ∈ P_y, Height.logHeight₁ (((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) := by
          rw [Height.logHeight₁_pow]
          exact add_le_add le_rfl (Height.logHeight₁_prod_le P_y _)
      _ = (h_K : ℝ) * Height.logHeight₁ y +
            ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Height.logHeight₁ ((balancedGen v : 𝓞 K) : K) := by
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Height.logHeight₁_zpow, Int.natAbs_neg]
      _ ≤ (h_K : ℝ) * Height.logHeight₁ y +
            ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                unitBalanceConstant K) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
          exact mul_le_mul_of_nonneg_left (balancedGen_logHeight₁_le v) (Nat.cast_nonneg _)
      _ = (h_K : ℝ) * Height.logHeight₁ y +
            (h_K : ℝ) * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            unitBalanceConstant K * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) := by
          have hsplit :
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                  unitBalanceConstant K)) =
              (h_K : ℝ) * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              unitBalanceConstant K * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) := by
            calc
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                  ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                    unitBalanceConstant K))
                = (∑ v ∈ P_y, (h_K : ℝ) * (((ord_y v).natAbs : ℝ) *
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) +
                  ∑ v ∈ P_y, unitBalanceConstant K * ((ord_y v).natAbs : ℝ) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    ring
              _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hsplit]
          ring
      _ ≤ (h_K : ℝ) * Height.logHeight₁ y +
            (h_K : ℝ) * (2 * Height.logHeight₁ y) +
            unitBalanceConstant K * ((2 / Real.log 2) * Height.logHeight₁ y) := by
          refine add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hord_logN_sum (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left hord_sum (unitBalanceConstant_nonneg K))
      _ = (3 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) * Height.logHeight₁ y := by
          ring
  -- Deduce c_t bound, weighted height sum bound, and A bounds
  set c_u : ℝ := 3 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2
  have hcu_nn : 0 ≤ c_u := by
    have hub := unitBalanceConstant_nonneg K
    dsimp only [c_u]
    positivity
  have hct_le : ∀ t : Fin (NumberField.Units.rank K),
      ((c t).natAbs : ℝ) ≤ unitCoordConstant K * c_u * Height.logHeight₁ y := by
    intro t
    have habs : ((c t).natAbs : ℝ) = |(c t : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs]
    have h1 := unit_repr_coord_abs_le ζ_sub.prop hu_y_eq t
    have h2 : unitCoordConstant K * Height.logHeight₁ ((u_y : 𝓞 K) : K) ≤
        unitCoordConstant K * (c_u * Height.logHeight₁ y) :=
      mul_le_mul_of_nonneg_left huy_height_le
        (zero_le_one.trans (one_le_unitCoordConstant K))
    linarith [show unitCoordConstant K * (c_u * Height.logHeight₁ y) =
      unitCoordConstant K * c_u * Height.logHeight₁ y by ring]
  have hHy_nn : 0 ≤ Height.logHeight₁ y := Height.zero_le_logHeight₁ y
  have hsum_eg_le :
      (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤
        genConstantH K * Height.logHeight₁ y := by
    have hcomp :
        (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) =
          ∑ idx : ι, ((e₀ idx).natAbs : ℝ) * Height.logHeight₁ ((g₀ idx : 𝓞 K) : K) := by
      dsimp only [g, e, Function.comp_def]
      exact equiv_fin.symm.sum_comp
        (fun idx : ι => ((e₀ idx).natAbs : ℝ) * Height.logHeight₁ ((g₀ idx : 𝓞 K) : K))
    rw [hcomp, Fintype.sum_sum_type]
    dsimp only [g₀, e₀, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort P_y (fun v =>
      (((w_K : ℤ) * ord_y v).natAbs : ℝ) * Height.logHeight₁ ((balancedGen v : 𝓞 K) : K))]
    have hleft :
        (∑ t : Fin (NumberField.Units.rank K),
          (((w_K : ℤ) * c t).natAbs : ℝ) *
            Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) ≤
          (w_K : ℝ) * unitCoordConstant K * c_u *
            (∑ t : Fin (NumberField.Units.rank K),
              Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) *
            Height.logHeight₁ y := by
      calc
        (∑ t : Fin (NumberField.Units.rank K),
            (((w_K : ℤ) * c t).natAbs : ℝ) *
              Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K))
          ≤ ∑ t : Fin (NumberField.Units.rank K),
              ((w_K : ℝ) * (unitCoordConstant K * c_u * Height.logHeight₁ y)) *
                Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ _)
            exact mul_le_mul_of_nonneg_left (hct_le t) (Nat.cast_nonneg _)
        _ = _ := by
            rw [← Finset.mul_sum]
            ring
    have hright :
        (∑ v ∈ P_y,
          (((w_K : ℤ) * ord_y v).natAbs : ℝ) *
            Height.logHeight₁ ((balancedGen v : 𝓞 K) : K)) ≤
          (w_K : ℝ) * (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
            Height.logHeight₁ y := by
      calc
        (∑ v ∈ P_y,
            (((w_K : ℤ) * ord_y v).natAbs : ℝ) *
              Height.logHeight₁ ((balancedGen v : 𝓞 K) : K))
          = (w_K : ℝ) * ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Height.logHeight₁ ((balancedGen v : 𝓞 K) : K) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, mul_assoc]
        _ ≤ (w_K : ℝ) * ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                unitBalanceConstant K) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left (balancedGen_logHeight₁_le v) (Nat.cast_nonneg _)
        _ = (w_K : ℝ) * ((h_K : ℝ) *
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              unitBalanceConstant K * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ))) := by
            congr 1
            calc
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                  ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                    unitBalanceConstant K))
                = (∑ v ∈ P_y, (h_K : ℝ) * (((ord_y v).natAbs : ℝ) *
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) +
                  ∑ v ∈ P_y, unitBalanceConstant K * ((ord_y v).natAbs : ℝ) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    ring
              _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (w_K : ℝ) * ((h_K : ℝ) * (2 * Height.logHeight₁ y) +
              unitBalanceConstant K * ((2 / Real.log 2) * Height.logHeight₁ y)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact add_le_add
              (mul_le_mul_of_nonneg_left hord_logN_sum (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hord_sum (unitBalanceConstant_nonneg K))
        _ = (w_K : ℝ) * (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
              Height.logHeight₁ y := by ring
    have hextra_nn :
        0 ≤ (1 + (w_K : ℝ) * (2 / Real.log 2) +
          (w_K : ℝ) * unitCoordConstant K * c_u * (1 + (NumberField.Units.rank K : ℝ))) *
          Height.logHeight₁ y := by
      have huc_nn : 0 ≤ unitCoordConstant K := zero_le_one.trans (one_le_unitCoordConstant K)
      positivity
    have hgenH_def :
        genConstantH K * Height.logHeight₁ y =
          (w_K : ℝ) * unitCoordConstant K * c_u *
            (∑ t : Fin (NumberField.Units.rank K),
              Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) *
            Height.logHeight₁ y +
          (w_K : ℝ) * (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
            Height.logHeight₁ y +
          (1 + (w_K : ℝ) * (2 / Real.log 2) +
            (w_K : ℝ) * unitCoordConstant K * c_u * (1 + (NumberField.Units.rank K : ℝ))) *
            Height.logHeight₁ y := by
      unfold genConstantH
      dsimp only [h_K, w_K, c_u]
      ring
    rw [hgenH_def]
    linarith
  -- Lower bound on A from Height.logHeight₁ z_tilde
  have hA_lower :
      (fieldExponent K : ℝ) * Height.logHeight₁ y ≤ (A : ℝ) * (genConstantW K * W_tilde) := by
    have hz_h : (fieldExponent K : ℝ) * Height.logHeight₁ y = Height.logHeight₁ z_tilde :=
      (Height.logHeight₁_pow y (fieldExponent K)).symm
    rw [hz_h, hz_prod]
    calc
      Height.logHeight₁ (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ))
        ≤ ∑ ℓ : Fin r_gen, Height.logHeight₁ (((g ℓ : 𝓞 K) : K) ^ (e ℓ)) :=
          Height.logHeight₁_prod_le _ _
      _ = ∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
          refine Finset.sum_congr rfl fun ℓ _ => Height.logHeight₁_zpow _ _
      _ ≤ ∑ ℓ : Fin r_gen, (A : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ _)
          exact_mod_cast hA_ge ℓ
      _ = (A : ℝ) * ∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (A : ℝ) * (genConstantW K * W_tilde) :=
          mul_le_mul_of_nonneg_left hsum_g_le (Nat.cast_nonneg A)
  -- Upper bound on A
  have hA_upper : (A : ℝ) ≤ genConstantH K * Height.logHeight₁ y := by
    obtain ⟨ℓ_max, _, hℓ_max⟩ := Finset.exists_mem_eq_sup' huniv_ne (fun ℓ => (e ℓ).natAbs)
    have hA_eq : A = (e ℓ_max).natAbs := hℓ_max
    rw [hA_eq]
    dsimp only [e, Function.comp_def]
    have huc_nn : 0 ≤ unitCoordConstant K := zero_le_one.trans (one_le_unitCoordConstant K)
    have hub : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
    have hfund : 0 ≤ ∑ t' : Fin (NumberField.Units.rank K),
        Height.logHeight₁ ((NumberField.Units.fundSystem K t' : 𝓞 K) : K) :=
      Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    rcases equiv_fin.symm ℓ_max with t | v
    · dsimp only [e₀, Sum.elim_inl]
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
      have h1 : (w_K : ℝ) * ((c t).natAbs : ℝ) ≤
          ((w_K : ℝ) * unitCoordConstant K * c_u) * Height.logHeight₁ y := by
        have hm := mul_le_mul_of_nonneg_left (hct_le t) (Nat.cast_nonneg w_K)
        linarith
      have hcoef : (w_K : ℝ) * unitCoordConstant K * c_u ≤ genConstantH K := by
        unfold genConstantH
        have hmain : (w_K : ℝ) * unitCoordConstant K * c_u * 1 ≤
            (w_K : ℝ) * unitCoordConstant K * c_u *
              (1 + (NumberField.Units.rank K : ℝ) +
                ∑ t' : Fin (NumberField.Units.rank K),
                  Height.logHeight₁ ((NumberField.Units.fundSystem K t' : 𝓞 K) : K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hrk : (0 : ℝ) ≤ (NumberField.Units.rank K : ℝ) := Nat.cast_nonneg _
          linarith
        have hw1 : (0 : ℝ) ≤ (w_K : ℝ) *
            (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2 + 2 / Real.log 2) := by
          positivity
        dsimp only [h_K, w_K, c_u] at hmain hw1 ⊢
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hHy_nn)
    · dsimp only [e₀, Sum.elim_inr]
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
      have hv_le : ((ord_y v.val).natAbs : ℝ) ≤ (2 / Real.log 2) * Height.logHeight₁ y := by
        have hsingle : ((ord_y v.val).natAbs : ℝ) ≤ ∑ v' ∈ P_y, ((ord_y v').natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' => ((ord_y v').natAbs : ℝ))
            (fun _ _ => Nat.cast_nonneg _) v.prop
        exact hsingle.trans hord_sum
      have h1 : (w_K : ℝ) * ((ord_y v.val).natAbs : ℝ) ≤
          ((w_K : ℝ) * (2 / Real.log 2)) * Height.logHeight₁ y := by
        have hm := mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg w_K)
        linarith
      have hcoef : (w_K : ℝ) * (2 / Real.log 2) ≤ genConstantH K := by
        unfold genConstantH
        have hterm3 : 0 ≤ (w_K : ℝ) * unitCoordConstant K * c_u *
            (1 + (NumberField.Units.rank K : ℝ) +
              ∑ t' : Fin (NumberField.Units.rank K),
                Height.logHeight₁ ((NumberField.Units.fundSystem K t' : 𝓞 K) : K)) := by
          positivity
        have hterm2 : 0 ≤ (w_K : ℝ) *
            (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) := by
          positivity
        dsimp only [h_K, w_K, c_u] at hterm2 hterm3 ⊢
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hHy_nn)
  exact ⟨r_gen, g, e, A, hr_pos, hA_pos, hg_ne, hz_prod, hg_unit_at_vx,
    hr_gen_bound, hsum_g_le, hsum_eg_le, hA_ge, hA_lower, hA_upper⟩

/-! ## Section 3: Measure-Free Integer Basis Shell & Simultaneous Adelic Pigeonhole -/

/-- Membership `r ∈ v.maximalIdeal.asIdeal ^ k` forces
`v (r : K) ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k)⁻¹`. -/
lemma finitePlace_le_of_mem_pow {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (k : ℕ) {r : 𝓞 K}
    (hr : r ∈ v.maximalIdeal.asIdeal ^ k) :
    v ((r : 𝓞 K) : K) ≤ (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ k)⁻¹ := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  by_cases hr0 : r = 0
  · subst hr0
    push_cast
    simp only [map_zero]
    positivity
  · have hspan_ne : Ideal.span {r} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hr0
    have hdvd : v.maximalIdeal.asIdeal ^ k ∣ Ideal.span {r} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hr)
    have h_em :=
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
        v.maximalIdeal.irreducible hspan_ne
    have hfin := finiteMultiplicity_of_emultiplicity_eq_natCast h_em
    have hk_le : k ≤ multiplicity v.maximalIdeal.asIdeal (Ideal.span {r}) :=
      hfin.le_multiplicity_of_pow_dvd hdvd
    have hmul1 := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v hr0
    have hpow_le :
        ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ k ≤
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (multiplicity v.maximalIdeal.asIdeal (Ideal.span {r})) := by
      have h1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      exact pow_le_pow_right₀ h1 hk_le
    have hpow_pos : (0 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ k :=
      pow_pos hN_pos k
    rw [le_inv_comm₀ (NumberField.FinitePlace.pos_iff.mpr
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hr0)) hpow_pos]
    calc
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ k
        ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (multiplicity v.maximalIdeal.asIdeal (Ideal.span {r})) := hpow_le
      _ = (v ((r : 𝓞 K) : K))⁻¹ := by
          have hv_ne : v ((r : 𝓞 K) : K) ≠ 0 :=
            (NumberField.FinitePlace.pos_iff.mpr
              (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hr0)).ne'
          exact eq_inv_of_mul_eq_one_right hmul1

/-- Elementary polar comparison on `ℂ \ {0}`: if `0 ≤ g`,
`|log ‖z₁‖ - log ‖z₂‖| ≤ (1 / 4) * exp (-g)`, and `|arg z₁ - arg z₂| ≤ (1 / 4) * exp (-g)`,
then `‖z₁ / z₂ - 1‖ ≤ exp (-g)`. -/
lemma complex_polar_ratio_sub_one_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {g : ℝ} (hg : 0 ≤ g)
    (hlog : |Real.log ‖z₁‖ - Real.log ‖z₂‖| ≤ (1 / 4) * Real.exp (-g))
    (harg : |Complex.arg z₁ - Complex.arg z₂| ≤ (1 / 4) * Real.exp (-g)) :
    ‖z₁ / z₂ - 1‖ ≤ Real.exp (-g) := by
  set ε : ℝ := Real.exp (-g)
  have hε_pos : 0 < ε := Real.exp_pos (-g)
  have hε_le1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set u : ℝ := Real.log ‖z₁‖ - Real.log ‖z₂‖
  set θ : ℝ := Complex.arg z₁ - Complex.arg z₂
  have hu_le : |u| ≤ (1 / 4) * ε := hlog
  have hθ_le : |θ| ≤ (1 / 4) * ε := harg
  -- 1. Bound |exp u - 1| ≤ 2 * |u| for |u| ≤ 1/2
  have hexp_u_le : |Real.exp u - 1| ≤ 2 * |u| := by
    have hu_half : |u| ≤ 1 / 2 := by linarith
    rcases le_or_gt 0 u with hu_nn | hu_neg
    · rw [abs_of_nonneg hu_nn]
      have hexp_ge1 : 1 ≤ Real.exp u := Real.one_le_exp hu_nn
      rw [abs_of_nonneg (by linarith)]
      have h1 : 1 - u ≤ Real.exp (-u) := by
        have := Real.add_one_le_exp (-u)
        linarith
      have hmul : (1 - u) * Real.exp u ≤ 1 := by
        calc
          (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_le2 : Real.exp u ≤ 2 := by
        have hu_le_half : u ≤ 1 / 2 := (le_abs_self u).trans hu_half
        nlinarith [Real.exp_pos u]
      nlinarith
    · rw [abs_of_neg hu_neg]
      have hexp_le1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu_neg.le
      have hexp_ge : 1 + u ≤ Real.exp u := by
        have := Real.add_one_le_exp u
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
  -- 2. Polar decomposition of z₁ / z₂
  have hz₁_pol := (Complex.norm_mul_exp_arg_mul_I z₁).symm
  have hz₂_pol := (Complex.norm_mul_exp_arg_mul_I z₂).symm
  have hnorm₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hnorm₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hratio_norm : ‖z₁‖ / ‖z₂‖ = Real.exp u := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_log hnorm₁_pos, Real.exp_log hnorm₂_pos]
  have hratio_pol :
      z₁ / z₂ = ((Real.exp u : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    have he₁ : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (↑(Complex.arg z₁) * Complex.I) /
          Complex.exp (↑(Complex.arg z₂) * Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      dsimp only [θ]
      push_cast
      ring
    rw [he₁, ← hratio_norm]
    push_cast
    conv_lhs => rw [hz₁_pol, hz₂_pol]
    have hexp₂_ne : Complex.exp (↑(Complex.arg z₂) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hn₂_ne : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm₂_pos.ne'
    field_simp [hexp₂_ne, hn₂_ne]
  -- 3. Triangle inequality on z₁ / z₂ - 1
  have hsplit :
      z₁ / z₂ - 1 =
        (((Real.exp u - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [hratio_pol]
    push_cast
    ring
  rw [hsplit]
  have hnorm_eθ : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hnorm_rot : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
    simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
  calc
    ‖(((Real.exp u - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
        (Complex.exp (Complex.I * (θ : ℂ)) - 1)‖
      ≤ ‖((Real.exp u - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ +
          ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := norm_add_le _ _
    _ = |Real.exp u - 1| + ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
          rw [norm_mul, hnorm_eθ, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * |u| + |θ| := add_le_add hexp_u_le hnorm_rot
    _ ≤ 2 * ((1 / 4) * ε) + (1 / 4) * ε := by linarith
    _ ≤ ε := by linarith

/-- Natural-number basis norm scale `1 + ⌈∑ i, ∑ w, w (b_i)⌉₊` for `NumberField.RingOfIntegers.basis K`. -/
noncomputable def shellBasisScale (K : Type*) [Field K] [NumberField K] : ℕ :=
  1 + Nat.ceil
    (∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      ∑ w : NumberField.InfinitePlace K,
        w (((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K)))

/-- Explicit archimedean shell constant `4 * shellBasisScale K` governing the measure-free integer
basis shell `B_shell ⊆ 𝓞 K`. -/
noncomputable def shellArchFactor (K : Type*) [Field K] [NumberField K] : ℝ :=
  4 * (shellBasisScale K : ℝ)

lemma shellArchFactor_ge_four (K : Type*) [Field K] [NumberField K] :
    (4 : ℝ) ≤ shellArchFactor K := by
  unfold shellArchFactor shellBasisScale
  have : (1 : ℝ) ≤ ((1 + Nat.ceil
      (∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
        ∑ w : NumberField.InfinitePlace K,
          w (((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K))) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right 1 _
  linarith

/-- Measure-free integer basis shell `B_shell ⊆ 𝓞 K` of cardinality `R_box ^ [K : ℚ]` whose
elements all lie in the uniform archimedean annulus `[B_arch / 3, B_arch]` across every infinite
place `w : InfinitePlace K` simultaneously (`B_arch = shellArchFactor K * R_box`). -/
lemma exists_integer_basis_shell {K : Type*} [Field K] [NumberField K]
    {R_box : ℕ} (hR_pos : 1 ≤ R_box) :
    ∃ B_shell : Finset (𝓞 K),
      B_shell.card = R_box ^ (Module.finrank ℚ K) ∧
      3 ≤ shellArchFactor K * (R_box : ℝ) ∧
      (∀ α ∈ B_shell, α ≠ 0) ∧
      (∀ α ∈ B_shell, ∀ w : NumberField.InfinitePlace K,
        shellArchFactor K * (R_box : ℝ) / 3 ≤ w ((α : 𝓞 K) : K) ∧
          w ((α : 𝓞 K) : K) ≤ shellArchFactor K * (R_box : ℝ)) := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Module.Basis ι ℤ (𝓞 K) := NumberField.RingOfIntegers.basis K
  let M : ℕ := shellBasisScale K
  have hM_ge1 : 1 ≤ M := Nat.le_add_right 1 _
  let N_shift : ℕ := 3 * M * R_box
  let Box : Finset (ι → ℤ) :=
    Fintype.piFinset (fun _ : ι => Finset.Ico (0 : ℤ) (R_box : ℤ))
  let φ : (ι → ℤ) → 𝓞 K :=
    fun c => (N_shift : 𝓞 K) + ∑ i : ι, (c i) • (b i)
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h_eq
    have hsum : b.equivFun.symm c₁ = b.equivFun.symm c₂ := by
      simpa only [Module.Basis.equivFun_symm_apply] using add_left_cancel h_eq
    exact b.equivFun.symm.injective hsum
  let B_shell : Finset (𝓞 K) := Box.image φ
  have hcard : B_shell.card = R_box ^ (Module.finrank ℚ K) := by
    rw [Finset.card_image_of_injective _ hφ_inj]
    dsimp only [Box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hIco : (Finset.Ico (0 : ℤ) (R_box : ℤ)).card = R_box := by simp [Int.card_Ico]
    have hcard_ι : Fintype.card ι = Module.finrank ℚ K := by
      rw [← NumberField.RingOfIntegers.rank K, Module.finrank_eq_card_basis b]
    rw [hIco, hcard_ι]
  have hB_ge3 : 3 ≤ shellArchFactor K * (R_box : ℝ) := by
    have h4 := shellArchFactor_ge_four K
    have hR1 : (1 : ℝ) ≤ (R_box : ℝ) := by exact_mod_cast hR_pos
    nlinarith
  have hw_bounds :
      ∀ α ∈ B_shell, ∀ w : NumberField.InfinitePlace K,
        shellArchFactor K * (R_box : ℝ) / 3 ≤ w ((α : 𝓞 K) : K) ∧
          w ((α : 𝓞 K) : K) ≤ shellArchFactor K * (R_box : ℝ) := by
    intro α hα w
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hα
    -- Norm of rational integer shift N_shift at w is N_shift
    have hw_shift : w (((N_shift : 𝓞 K) : K)) = 3 * (M : ℝ) * (R_box : ℝ) := by
      have hcoe : (((N_shift : 𝓞 K) : K)) = (N_shift : K) := by norm_cast
      rw [hcoe, ← NumberField.InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      dsimp only [N_shift]
      push_cast
      ring
    -- Bound norm of perturbation δ = ∑ i, c i • b i
    set δ : 𝓞 K := ∑ i : ι, (c i) • (b i)
    have hw_δ : w ((δ : 𝓞 K) : K) ≤ (M : ℝ) * (R_box : ℝ) := by
      have hcoe_δ : ((δ : 𝓞 K) : K) = ∑ i : ι, ((c i : K) * ((b i : 𝓞 K) : K)) := by
        dsimp only [δ]
        push_cast
        refine Finset.sum_congr rfl fun i _ => by simp [zsmul_eq_mul]
      rw [hcoe_δ]
      calc
        w (∑ i : ι, ((c i : K) * ((b i : 𝓞 K) : K)))
          ≤ ∑ i : ι, w ((c i : K) * ((b i : 𝓞 K) : K)) := by
            rw [← NumberField.InfinitePlace.norm_embedding_eq, map_sum]
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun i _ => NumberField.InfinitePlace.norm_embedding_eq w _
        _ ≤ ∑ i : ι, (R_box : ℝ) * w ((b i : 𝓞 K) : K) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [map_mul]
            have hci := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hc i)
            have hwc : w (c i : K) ≤ (R_box : ℝ) := by
              rw [← NumberField.InfinitePlace.norm_embedding_eq, map_intCast,
                Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hci.1)]
              exact_mod_cast hci.2.le
            exact mul_le_mul_of_nonneg_right hwc (apply_nonneg w _)
        _ = (R_box : ℝ) * ∑ i : ι, w ((b i : 𝓞 K) : K) := by rw [← Finset.mul_sum]
        _ ≤ (R_box : ℝ) * (M : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h1 :
                (∑ i : ι, w ((b i : 𝓞 K) : K)) ≤
                  ∑ i : ι, ∑ w' : NumberField.InfinitePlace K, w' ((b i : 𝓞 K) : K) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Finset.single_le_sum (fun w' _ => apply_nonneg w' _) (Finset.mem_univ w)
            have h2 :
                (∑ i : ι, ∑ w' : NumberField.InfinitePlace K, w' ((b i : 𝓞 K) : K)) ≤ (M : ℝ) := by
              dsimp only [M, shellBasisScale]
              push_cast
              linarith [Nat.le_ceil
                (∑ i : ι, ∑ w' : NumberField.InfinitePlace K, w' ((b i : 𝓞 K) : K))]
            exact h1.trans h2
        _ = (M : ℝ) * (R_box : ℝ) := mul_comm _ _
    have hφ_coe : ((φ c : 𝓞 K) : K) = (((N_shift : 𝓞 K) : K)) + ((δ : 𝓞 K) : K) := by
      dsimp only [φ, δ]
      push_cast
      rfl
    have hfactor : shellArchFactor K * (R_box : ℝ) = 4 * (M : ℝ) * (R_box : ℝ) := by
      dsimp only [shellArchFactor, M]
    have hMR_pos : 0 < (M : ℝ) * (R_box : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      have : (1 : ℝ) ≤ (R_box : ℝ) := by exact_mod_cast hR_pos
      positivity
    constructor
    · -- Lower bound: w (N_shift) ≤ w (φ c) + w (-δ)
      have hsub : (((N_shift : 𝓞 K) : K)) = ((φ c : 𝓞 K) : K) + (-((δ : 𝓞 K) : K)) := by
        rw [hφ_coe]
        ring
      have htri : w (((N_shift : 𝓞 K) : K)) ≤
          w ((φ c : 𝓞 K) : K) + w (-((δ : 𝓞 K) : K)) := by
        rw [hsub]
        exact w.val.add_le _ _
      have hneg : w (-((δ : 𝓞 K) : K)) = w ((δ : 𝓞 K) : K) := w.val.map_neg _
      rw [hneg, hw_shift] at htri
      rw [hfactor]
      linarith
    · -- Upper bound: w (φ c) ≤ w (N_shift) + w δ
      have htri : w ((φ c : 𝓞 K) : K) ≤
          w (((N_shift : 𝓞 K) : K)) + w ((δ : 𝓞 K) : K) := by
        rw [hφ_coe]
        exact w.val.add_le _ _
      rw [hw_shift] at htri
      rw [hfactor]
      linarith
  have hα_ne : ∀ α ∈ B_shell, α ≠ 0 := by
    intro α hα h0
    let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
    have hlow := (hw_bounds α hα w₀).1
    subst h0
    have hz : w₀ (((0 : 𝓞 K) : K)) = 0 := by simp
    linarith
  exact ⟨B_shell, hcard, hB_ge3, hα_ne, hw_bounds⟩

/-- Elementary cardinality upper bound `((Finset.Icc ⌊u⌋ ⌊v⌋).card : ℝ) ≤ (v - u) + 2` for
`u ≤ v`. -/
lemma card_Icc_floor_le {u v : ℝ} (huv : u ≤ v) :
    ((Finset.Icc ⌊u⌋ ⌊v⌋).card : ℝ) ≤ (v - u) + 2 := by
  have hfl : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono huv
  have hcard : ((Finset.Icc ⌊u⌋ ⌊v⌋).card : ℤ) = ⌊v⌋ + 1 - ⌊u⌋ := by
    rw [Int.card_Icc]
    omega
  have hcast : ((Finset.Icc ⌊u⌋ ⌊v⌋).card : ℝ) = (⌊v⌋ : ℝ) + 1 - (⌊u⌋ : ℝ) := by
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hcard
    push_cast at hc
    exact hc
  rw [hcast]
  have hv_le : (⌊v⌋ : ℝ) ≤ v := Int.floor_le v
  have hu_gt : u - 1 < (⌊u⌋ : ℝ) := by
    have h := Int.lt_floor_add_one u
    linarith
  linarith

/-- Elementary `Real.log 3 < 2` bound without numerical approximations (`3 < 4 ≤ exp 2`). -/
lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- If `g ∈ 𝓞 K` satisfies `v (g : K) = 1` for every `v ∈ S_fin`, then `Ideal.Quotient.mk Q₀ g`
is invertible in `𝓞 K ⧸ Q₀` where `Q₀ = ∏ v ∈ S_fin, v.maximalIdeal ^ (e_fin v)`. -/
lemma exists_quotient_unit_of_finitePlace_eq_one {K : Type*} [Field K] [NumberField K]
    (S_fin : Finset (NumberField.FinitePlace K)) (e_fin : NumberField.FinitePlace K → ℕ)
    {g : 𝓞 K} (hg : ∀ v ∈ S_fin, v ((g : 𝓞 K) : K) = 1) :
    let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
    ∃ u : (𝓞 K ⧸ Q₀)ˣ, (u : 𝓞 K ⧸ Q₀) = Ideal.Quotient.mk Q₀ g := by
  intro Q₀
  have hcop : IsCoprime (Ideal.span {g}) Q₀ := by
    dsimp only [Q₀]
    refine IsCoprime.prod_right fun v hv => IsCoprime.pow_right ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne_top
    have hle_max : Ideal.span {g} ⊔ v.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal :=
      (v.maximalIdeal.isMaximal.eq_of_le hne_top le_sup_right).symm
    have hmem : g ∈ v.maximalIdeal.asIdeal := by
      have h1 : Ideal.span {g} ≤ v.maximalIdeal.asIdeal :=
        le_sup_left.trans (hle_max.le)
      exact (Ideal.span_singleton_le_iff_mem v.maximalIdeal.asIdeal).mp h1
    have hlt : v ((g : 𝓞 K) : K) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq,
        NumberField.RingOfIntegers.coe_eq_algebraMap,
        NumberField.FinitePlace.norm_lt_one_iff_mem]
      exact hmem
    linarith [hg v hv]
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
  have hmul_one :
      (Ideal.Quotient.mk Q₀ g) * (Ideal.Quotient.mk Q₀ c) = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk Q₀)]
    have hdiff : g * c - 1 = -b := by linear_combination hab
    rw [Ideal.Quotient.eq]
    rw [hdiff]
    exact Q₀.neg_mem hb
  exact ⟨⟨Ideal.Quotient.mk Q₀ g, Ideal.Quotient.mk Q₀ c, hmul_one,
    by rw [mul_comm]; exact hmul_one⟩, rfl⟩

/-- Consequence of residue equality in `𝓞 K ⧸ Q₀`: if `(mk α₁) * ∏ (u_mod ℓ)^(f₁ ℓ) =
(mk α₂) * ∏ (u_mod ℓ)^(f₂ ℓ)`, then at every `v ∈ S_fin`,
`v (α₁ * ∏ g_ℓ^(f₁ ℓ - f₂ ℓ) - α₂) ≤ ((absNorm v) ^ (e_fin v))⁻¹`. -/
lemma finitePlace_sub_le_of_quotient_eq {K : Type*} [Field K] [NumberField K]
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K)
    (S_fin : Finset (NumberField.FinitePlace K)) (e_fin : NumberField.FinitePlace K → ℕ)
    (hg_unit : ∀ v ∈ S_fin, ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1)
    (u_mod : Fin r_gen → (𝓞 K ⧸ (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)))ˣ)
    (hu_mod : ∀ ℓ : Fin r_gen,
      (u_mod ℓ : 𝓞 K ⧸ (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v))) =
        Ideal.Quotient.mk _ (g ℓ))
    {α₁ α₂ : 𝓞 K} {f₁ f₂ : Fin r_gen → ℤ}
    (heq :
      Ideal.Quotient.mk (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)) α₁ *
        (∏ ℓ : Fin r_gen, ((u_mod ℓ ^ (f₁ ℓ) :
          (𝓞 K ⧸ (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)))ˣ) :
          𝓞 K ⧸ (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)))) =
      Ideal.Quotient.mk (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)) α₂ *
        (∏ ℓ : Fin r_gen, ((u_mod ℓ ^ (f₂ ℓ) :
          (𝓞 K ⧸ (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)))ˣ) :
          𝓞 K ⧸ (∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v))))) :
    ∀ v ∈ S_fin,
      v (((α₁ : 𝓞 K) : K) *
          (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f₁ ℓ - f₂ ℓ)) -
        ((α₂ : 𝓞 K) : K)) ≤
        (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹ := by
  let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
  let d : Fin r_gen → ℤ := fun ℓ => f₁ ℓ - f₂ ℓ
  let d_pos : Fin r_gen → ℕ := fun ℓ => (d ℓ).toNat
  let d_neg : Fin r_gen → ℕ := fun ℓ => (-d ℓ).toNat
  have hd_split : ∀ ℓ : Fin r_gen, d ℓ = (d_pos ℓ : ℤ) - (d_neg ℓ : ℤ) := by
    intro ℓ
    dsimp only [d_pos, d_neg]
    omega
  let mult_factor : 𝓞 K ⧸ Q₀ :=
    ∏ ℓ : Fin r_gen, (((u_mod ℓ) ^ (-f₂ ℓ + (d_neg ℓ : ℤ)) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀)
  have hmul := congrArg (· * mult_factor) heq
  have hlhs :
      Ideal.Quotient.mk Q₀ α₁ *
        (∏ ℓ : Fin r_gen, (((u_mod ℓ) ^ (f₁ ℓ) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀)) * mult_factor =
      Ideal.Quotient.mk Q₀ (α₁ * ∏ ℓ : Fin r_gen, (g ℓ) ^ (d_pos ℓ)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have hprod_eq :
        (∏ ℓ : Fin r_gen,
          (((u_mod ℓ) ^ (f₁ ℓ) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀) *
            (((u_mod ℓ) ^ (-f₂ ℓ + (d_neg ℓ : ℤ)) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀)) =
        Ideal.Quotient.mk Q₀ (∏ ℓ : Fin r_gen, (g ℓ) ^ (d_pos ℓ)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [← Units.val_mul, ← zpow_add]
      have hexp : f₁ ℓ + (-f₂ ℓ + (d_neg ℓ : ℤ)) = (d_pos ℓ : ℤ) := by
        have := hd_split ℓ
        dsimp only [d] at this
        omega
      rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, hu_mod ℓ, map_pow]
    rw [hprod_eq, ← map_mul]
  have hrhs :
      Ideal.Quotient.mk Q₀ α₂ *
        (∏ ℓ : Fin r_gen, (((u_mod ℓ) ^ (f₂ ℓ) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀)) * mult_factor =
      Ideal.Quotient.mk Q₀ (α₂ * ∏ ℓ : Fin r_gen, (g ℓ) ^ (d_neg ℓ)) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have hprod_eq :
        (∏ ℓ : Fin r_gen,
          (((u_mod ℓ) ^ (f₂ ℓ) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀) *
            (((u_mod ℓ) ^ (-f₂ ℓ + (d_neg ℓ : ℤ)) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀)) =
        Ideal.Quotient.mk Q₀ (∏ ℓ : Fin r_gen, (g ℓ) ^ (d_neg ℓ)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [← Units.val_mul, ← zpow_add]
      have hexp : f₂ ℓ + (-f₂ ℓ + (d_neg ℓ : ℤ)) = (d_neg ℓ : ℤ) := by omega
      rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, hu_mod ℓ, map_pow]
    rw [hprod_eq, ← map_mul]
  rw [hlhs, hrhs, Ideal.Quotient.eq] at hmul
  intro v hv
  have hmem_v :
      α₁ * (∏ ℓ : Fin r_gen, (g ℓ) ^ (d_pos ℓ)) -
        α₂ * (∏ ℓ : Fin r_gen, (g ℓ) ^ (d_neg ℓ)) ∈
      v.maximalIdeal.asIdeal ^ (e_fin v) := by
    have hdvd : v.maximalIdeal.asIdeal ^ (e_fin v) ∣ Q₀ :=
      Finset.dvd_prod_of_mem (fun u => u.maximalIdeal.asIdeal ^ (e_fin u)) hv
    exact (Ideal.dvd_iff_le.mp hdvd) hmul
  have hv_int := finitePlace_le_of_mem_pow v (e_fin v) hmem_v
  have hv_neg1 : v (((∏ ℓ : Fin r_gen, (g ℓ) ^ (d_neg ℓ) : 𝓞 K) : K)) = 1 := by
    push_cast
    rw [map_prod]
    refine Finset.prod_eq_one fun ℓ _ => ?_
    rw [map_pow, hg_unit v hv ℓ, one_pow]
  have hident :
      (((α₁ * (∏ ℓ : Fin r_gen, (g ℓ) ^ (d_pos ℓ)) -
          α₂ * (∏ ℓ : Fin r_gen, (g ℓ) ^ (d_neg ℓ)) : 𝓞 K) : K)) =
        (((α₁ : 𝓞 K) : K) * (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f₁ ℓ - f₂ ℓ)) -
          ((α₂ : 𝓞 K) : K)) *
        (((∏ ℓ : Fin r_gen, (g ℓ) ^ (d_neg ℓ) : 𝓞 K) : K)) := by
    push_cast
    rw [sub_mul, mul_assoc, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    have hg_ne0 : ((g ℓ : 𝓞 K) : K) ≠ 0 := by
      intro h0
      have h1 := hg_unit v hv ℓ
      rw [h0, map_zero] at h1
      norm_num at h1
    rw [show f₁ ℓ - f₂ ℓ = (d_pos ℓ : ℤ) - (d_neg ℓ : ℤ) from hd_split ℓ,
      zpow_sub₀ hg_ne0, zpow_natCast, zpow_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ hg_ne0)]
  rw [hident, map_mul, hv_neg1, mul_one] at hv_int
  exact hv_int

/-- Simultaneous Adelic Pigeonhole Theorem over `K`:
sorts `[1, J] × B_shell` across `(𝓞 K ⧸ Q₀) ×` active complex polar boxes `×` `[0, μ) ^ r_gen`
fractional-part boxes, and deduces `j`-distinctness in the winning bucket directly from the
global Product Formula `NumberField.prod_abs_eq_one` whenever `[K : ℚ] * log (2 * B_arch) < G_tot`. -/
theorem exists_shell_pigeonhole {K : Type*} [Field K] [NumberField K]
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    {J μ : ℕ} (hJ : 1 ≤ J) (hμ : 1 ≤ μ)
    (f : ℕ → Fin r_gen → ℤ) (p_err : ℕ → Fin r_gen → ℝ)
    (hp_err : ∀ j ∈ Finset.Icc 1 J, ∀ ℓ : Fin r_gen,
      -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2)
    (S_fin : Finset (NumberField.FinitePlace K)) (e_fin : NumberField.FinitePlace K → ℕ)
    (hg_unit : ∀ v ∈ S_fin, ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1)
    (g_arch : NumberField.InfinitePlace K → ℝ) (hg_nn : ∀ w, 0 ≤ g_arch w)
    {L_bound : ℝ} (hL_one : 1 ≤ L_bound)
    (hL_log : ∀ j ∈ Finset.Icc 1 J, ∀ w : NumberField.InfinitePlace K,
      0 < g_arch w →
        |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)))| ≤ L_bound)
    {R_box : ℕ} (hR_pos : 1 ≤ R_box)
    (hG_gt :
      (Module.finrank ℚ K : ℝ) * Real.log (2 * (shellArchFactor K * (R_box : ℝ))) <
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) :
    let B_arch : ℝ := shellArchFactor K * (R_box : ℝ)
    let δ_fin : NumberField.FinitePlace K → ℝ :=
      fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
    let G_tot : ℝ :=
      (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
    ∃ (Jset : Finset ℕ) (ρ_map : ℕ → 𝓞 K),
      Jset.Nonempty ∧
      Jset ⊆ Finset.Icc 1 J ∧
      (J : ℝ) * ((R_box : ℝ) ^ (Module.finrank ℚ K)) ≤
        (Jset.card : ℝ) *
          ((μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp G_tot) ∧
      (∀ j ∈ Jset, ρ_map j ≠ 0) ∧
      (∀ j ∈ Jset, ∀ w : NumberField.InfinitePlace K,
        w ((ρ_map j : 𝓞 K) : K) ≤ B_arch) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ ℓ : Fin r_gen,
        |p_err j₁ ℓ - p_err j₂ ℓ| ≤ 1 / (μ : ℝ)) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ v ∈ S_fin,
        v (((ρ_map j₁ : 𝓞 K) : K) *
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j₁ ℓ - f j₂ ℓ)) -
          ((ρ_map j₂ : 𝓞 K) : K)) ≤ δ_fin v) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ w : NumberField.InfinitePlace K,
        0 < g_arch w →
          w ((((ρ_map j₁ : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j₁ ℓ - f j₂ ℓ))) /
            ((ρ_map j₂ : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch w)) := by
  intro B_arch δ_fin G_tot
  obtain ⟨B_shell, hcard_shell, hB_ge3, hα_ne, hw_bounds⟩ :=
    exists_integer_basis_shell (K := K) hR_pos
  have hB_pos : 0 < B_arch := by linarith
  let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
  have hQ₀_norm :
      Ideal.absNorm Q₀ =
        ∏ v ∈ S_fin, (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (e_fin v) := by
    dsimp only [Q₀]
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => map_pow _ _ _
  have hQ₀_pos : 0 < Ideal.absNorm Q₀ := by
    rw [hQ₀_norm]
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    exact zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hQ₀_fin : Finite (𝓞 K ⧸ Q₀) :=
    (Ideal.absNorm_ne_zero_iff Q₀).mp hQ₀_pos.ne'
  have hcard_Q₀ : Nat.card (𝓞 K ⧸ Q₀) = Ideal.absNorm Q₀ :=
    (Submodule.cardQuot_apply Q₀).symm
  let equiv_Q₀ : (𝓞 K ⧸ Q₀) ≃ Fin (Ideal.absNorm Q₀) := by
    let _ : Finite (𝓞 K ⧸ Q₀) := hQ₀_fin
    exact hcard_Q₀ ▸ Finite.equivFin (𝓞 K ⧸ Q₀)
  have hex_umod : ∀ ℓ : Fin r_gen, ∃ u : (𝓞 K ⧸ Q₀)ˣ,
      (u : 𝓞 K ⧸ Q₀) = Ideal.Quotient.mk Q₀ (g ℓ) :=
    fun ℓ => exists_quotient_unit_of_finitePlace_eq_one S_fin e_fin
      (fun v hv => hg_unit v hv ℓ)
  choose u_mod hu_mod using hex_umod
  let κ : NumberField.InfinitePlace K → ℝ := fun w => 4 * Real.exp (g_arch w)
  let I_mag : NumberField.InfinitePlace K → Finset ℤ :=
    fun w => Finset.Icc
      ⌊κ w * (Real.log B_arch - L_bound - 2)⌋
      ⌊κ w * (Real.log B_arch + L_bound + 2)⌋
  let I_arg : NumberField.InfinitePlace K → Finset ℤ :=
    fun w =>
      if w.IsReal then ({0, ⌊κ w * Real.pi⌋} : Finset ℤ)
      else Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋
  let polarBox : NumberField.InfinitePlace K → Finset (ℤ × ℤ) :=
    fun w => if 0 < g_arch w then I_mag w ×ˢ I_arg w else ({(0, 0)} : Finset (ℤ × ℤ))
  let ξ_val : ℕ → 𝓞 K → K :=
    fun j α => ((α : 𝓞 K) : K) * ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)
  have hξ_ne : ∀ j (α : 𝓞 K), α ≠ 0 → ξ_val j α ≠ 0 := by
    intro j α hα
    refine mul_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα) ?_
    refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
    exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
  let Φ_res : ℕ × 𝓞 K → Fin (Ideal.absNorm Q₀) :=
    fun p => equiv_Q₀ (Ideal.Quotient.mk Q₀ p.2 *
      ∏ ℓ : Fin r_gen, (((u_mod ℓ) ^ (f p.1 ℓ) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀))
  let Φ_arch : ℕ × 𝓞 K → (NumberField.InfinitePlace K → ℤ × ℤ) :=
    fun p w =>
      if 0 < g_arch w then
        (⌊κ w * Real.log (w (ξ_val p.1 p.2))⌋,
         ⌊κ w * Complex.arg (w.embedding (ξ_val p.1 p.2))⌋)
      else (0, 0)
  let Φ_err : ℕ × 𝓞 K → (Fin r_gen → ℤ) :=
    fun p ℓ => ⌊(μ : ℝ) * (1 / 2 - p_err p.1 ℓ)⌋
  let BucketSet :=
    (Finset.univ : Finset (Fin (Ideal.absNorm Q₀))) ×ˢ
      (Fintype.piFinset polarBox ×ˢ
        Fintype.piFinset (fun (_ : Fin r_gen) => Finset.Ico (0 : ℤ) (μ : ℤ)))
  let Φ := fun p : ℕ × 𝓞 K => (Φ_res p, (Φ_arch p, Φ_err p))
  let Domain : Finset (ℕ × 𝓞 K) := Finset.Icc 1 J ×ˢ B_shell
  have hΦ_maps : ∀ p ∈ Domain, Φ p ∈ BucketSet := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hj_mem, hα_mem⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp only [Φ, Φ_arch, polarBox]
      by_cases hgw : 0 < g_arch w
      · simp only [hgw, ↓reduceIte, Finset.mem_product]
        have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
        have hξ0 : ξ_val p.1 p.2 ≠ 0 := hξ_ne p.1 p.2 (hα_ne p.2 hα_mem)
        constructor
        · dsimp only [I_mag]
          rw [Finset.mem_Icc]
          have hwα := hw_bounds p.2 hα_mem w
          have hwα_pos : 0 < w ((p.2 : 𝓞 K) : K) := by linarith
          have hΓ_pos : 0 < w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p.1 ℓ)) := by
            refine NumberField.InfinitePlace.pos_iff.mpr ?_
            refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
            exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
          have hlog_ξ :
              Real.log (w (ξ_val p.1 p.2)) =
                Real.log (w ((p.2 : 𝓞 K) : K)) +
                  Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p.1 ℓ))) := by
            dsimp only [ξ_val]
            rw [map_mul, Real.log_mul hwα_pos.ne' hΓ_pos.ne']
          have hlog_α_low : Real.log B_arch - 2 ≤ Real.log (w ((p.2 : 𝓞 K) : K)) := by
            have h1 := Real.log_le_log (by positivity) hwα.1
            rw [Real.log_div hB_pos.ne' (by norm_num)] at h1
            have h3 := log_three_lt_two
            linarith
          have hlog_α_up : Real.log (w ((p.2 : 𝓞 K) : K)) ≤ Real.log B_arch :=
            Real.log_le_log hwα_pos hwα.2
          have hlog_Γ := abs_le.mp (hL_log p.1 hj_mem w hgw)
          constructor
          · exact Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le)
          · exact Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le)
        · dsimp only [I_arg]
          by_cases hw_real : w.IsReal
          · simp only [hw_real, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            set r : ℝ := w.embedding_of_isReal hw_real (ξ_val p.1 p.2)
            have hr_eq : (r : ℂ) = w.embedding (ξ_val p.1 p.2) :=
              NumberField.InfinitePlace.embedding_of_isReal_apply hw_real _
            rw [← hr_eq]
            by_cases hr_nn : 0 ≤ r
            · left
              rw [Complex.arg_ofReal_of_nonneg hr_nn, mul_zero, Int.floor_zero]
            · right
              rw [Complex.arg_ofReal_of_neg (lt_of_not_ge hr_nn)]
          · simp only [hw_real, ↓reduceIte, Finset.mem_Icc]
            have harg1 : -4 ≤ Complex.arg (w.embedding (ξ_val p.1 p.2)) := by
              have h1 := Complex.neg_pi_lt_arg (w.embedding (ξ_val p.1 p.2))
              have h2 := Real.pi_lt_four
              linarith
            have harg2 : Complex.arg (w.embedding (ξ_val p.1 p.2)) ≤ 4 :=
              (Complex.arg_le_pi _).trans Real.pi_lt_four.le
            constructor
            · exact Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])
            · exact Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])
      · simp only [hgw, ↓reduceIte, Finset.mem_singleton]
    · refine Fintype.mem_piFinset.mpr fun ℓ => ?_
      dsimp only [Φ, Φ_err]
      rw [Finset.mem_Ico]
      have hp := hp_err p.1 hj_mem ℓ
      have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
      constructor
      · exact Int.floor_nonneg.mpr (by nlinarith)
      · rw [Int.floor_lt]
        push_cast
        nlinarith
  have hpolar_card :
      ∀ w : NumberField.InfinitePlace K,
        ((polarBox w).card : ℝ) ≤
          (544 * (L_bound + 2)) * Real.exp ((w.mult : ℝ) * g_arch w) := by
    intro w
    dsimp only [polarBox]
    by_cases hgw : 0 < g_arch w
    · simp only [hgw, ↓reduceIte, Finset.card_product, Nat.cast_mul]
      have hexp_ge1 : 1 ≤ Real.exp (g_arch w) :=
        Real.one_le_exp (hg_nn w)
      have hκ_eq : κ w = 4 * Real.exp (g_arch w) := rfl
      have hmag_le : ((I_mag w).card : ℝ) ≤ 16 * (L_bound + 2) * Real.exp (g_arch w) := by
        dsimp only [I_mag]
        have huv : κ w * (Real.log B_arch - L_bound - 2) ≤
            κ w * (Real.log B_arch + L_bound + 2) := by
          have hκ_nn : 0 ≤ κ w := by rw [hκ_eq]; positivity
          nlinarith
        have hc := card_Icc_floor_le huv
        rw [hκ_eq] at hc
        nlinarith
      dsimp only [I_arg]
      by_cases hw_real : w.IsReal
      · simp only [hw_real, ↓reduceIte]
        have hmult1 : w.mult = 1 := hw_real.mult_eq_one
        rw [hmult1, Nat.cast_one, one_mul]
        have harg_le : (({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card : ℝ) ≤ 2 := by
          have hnat : ({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          exact_mod_cast hnat
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        nlinarith [Real.exp_pos (g_arch w)]
      · simp only [hw_real, ↓reduceIte]
        have hw_comp : w.IsComplex :=
          (NumberField.InfinitePlace.not_isReal_iff_isComplex).mp hw_real
        have hmult2 : w.mult = 2 := hw_comp.mult_eq_two
        rw [hmult2, Nat.cast_ofNat]
        have huv_arg : -4 * κ w ≤ 4 * κ w := by
          have : 0 < κ w := by rw [hκ_eq]; positivity
          linarith
        have hc_arg := card_Icc_floor_le huv_arg
        rw [hκ_eq] at hc_arg
        have harg_le : ((Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋).card : ℝ) ≤
            34 * Real.exp (g_arch w) := by
          rw [hκ_eq]
          linarith
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        have hexp2 : Real.exp (g_arch w) * Real.exp (g_arch w) = Real.exp (2 * g_arch w) := by
          rw [← Real.exp_add]
          ring_nf
        nlinarith [Real.exp_pos (2 * g_arch w)]
    · simp only [hgw, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
      have hexp_ge1 : 1 ≤ Real.exp ((w.mult : ℝ) * g_arch w) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hg_nn w))
      nlinarith
  have hBucket_le :
      (BucketSet.card : ℝ) ≤
        (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) * Real.exp G_tot := by
    dsimp only [BucketSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const]
    have hIco : (Finset.Ico (0 : ℤ) (μ : ℤ)).card = μ := by simp [Int.card_Ico]
    have hfin_card : (Finset.univ : Finset (Fin r_gen)).card = r_gen := by simp
    rw [hIco, hfin_card]
    push_cast
    have hQ₀_exp :
        (Ideal.absNorm Q₀ : ℝ) =
          Real.exp (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [hQ₀_norm, Real.exp_sum]
      push_cast
      refine Finset.prod_congr rfl fun v _ => ?_
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      rw [mul_comm (e_fin v : ℝ), Real.exp_mul, Real.exp_log hN_pos, Real.rpow_natCast]
    have hpolar_prod :
        (∏ w : NumberField.InfinitePlace K, ((polarBox w).card : ℝ)) ≤
          ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
      calc
        (∏ w : NumberField.InfinitePlace K, ((polarBox w).card : ℝ))
          ≤ ∏ w : NumberField.InfinitePlace K,
              ((544 * (L_bound + 2)) * Real.exp ((w.mult : ℝ) * g_arch w)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun w _ => hpolar_card w)
        _ = ((544 * (L_bound + 2)) ^ (Fintype.card (NumberField.InfinitePlace K))) *
              Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        _ ≤ ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
              Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            have hcard_inf : Fintype.card (NumberField.InfinitePlace K) ≤ Module.finrank ℚ K := by
              calc
                Fintype.card (NumberField.InfinitePlace K)
                  = ∑ _u : NumberField.InfinitePlace K, 1 := by
                      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
                _ ≤ ∑ u : NumberField.InfinitePlace K, u.mult :=
                      Finset.sum_le_sum fun u _ => NumberField.InfinitePlace.mult_pos
                _ = Module.finrank ℚ K := NumberField.InfinitePlace.sum_mult_eq
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) hcard_inf) (Real.exp_pos _).le
    rw [hQ₀_exp]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpolar_prod (pow_nonneg (Nat.cast_nonneg μ) r_gen))
      (Real.exp_pos (∑ v ∈ S_fin,
        (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))).le
    have hrhs_eq :
        Real.exp (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
          ((((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) *
            (μ : ℝ) ^ r_gen) =
        (μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) * Real.exp G_tot := by
      dsimp only [G_tot]
      rw [Real.exp_add]
      ring
    linarith
  have hDom_card : Domain.card = J * R_box ^ (Module.finrank ℚ K) := by
    dsimp only [Domain]
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, hcard_shell]
  have hDom_pos : 0 < Domain.card := by
    rw [hDom_card]
    exact mul_pos hJ (pow_pos hR_pos _)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hDom_pos
  have hBucket_ne : BucketSet.Nonempty := ⟨Φ p₀, hΦ_maps p₀ hp₀⟩
  obtain ⟨b_win, _, hb_max⟩ :=
    Finset.exists_max_image BucketSet (fun b => ({p ∈ Domain | Φ p = b}).card) hBucket_ne
  let Fiber := Domain.filter fun p => Φ p = b_win
  have hDom_le_mul : Domain.card ≤ BucketSet.card * Fiber.card := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_maps]
    calc
      ∑ b ∈ BucketSet, ({p ∈ Domain | Φ p = b}).card
        ≤ ∑ _b ∈ BucketSet, Fiber.card := Finset.sum_le_sum fun b hb => hb_max b hb
      _ = BucketSet.card * Fiber.card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hFiber_pos : 0 < Fiber.card := by
    by_contra h0
    have hf0 : Fiber.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hf0, mul_zero] at hDom_le_mul
    omega
  have hFiber_ne : Fiber.Nonempty := Finset.card_pos.mp hFiber_pos
  have hpair_res :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ v ∈ S_fin,
          v (((p₁.2 : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) -
            ((p₂.2 : 𝓞 K) : K)) ≤ δ_fin v := by
    intro p₁ p₂ hp₁ hp₂
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have hres_eq : Φ_res p₁ = Φ_res p₂ := congrArg Prod.fst hΦ_eq
    have hq_eq := equiv_Q₀.injective hres_eq
    exact finitePlace_sub_le_of_quotient_eq g S_fin e_fin hg_unit u_mod hu_mod hq_eq
  have hpair_arch :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ w : NumberField.InfinitePlace K, 0 < g_arch w →
          w ((((p₁.2 : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ))) /
            ((p₂.2 : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch w) := by
    intro p₁ p₂ hp₁ hp₂ w hgw
    have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    have hξ₁_ne : ξ_val p₁.1 p₁.2 ≠ 0 := hξ_ne p₁.1 p₁.2 (hα_ne p₁.2 hα₁_mem)
    have hξ₂_ne : ξ_val p₂.1 p₂.2 ≠ 0 := hξ_ne p₂.1 p₂.2 (hα_ne p₂.2 hα₂_mem)
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have harch_eq : Φ_arch p₁ w = Φ_arch p₂ w :=
      congr_fun (congrArg (fun x => x.2.1) hΦ_eq) w
    dsimp only [Φ_arch] at harch_eq
    simp only [hgw, ↓reduceIte, Prod.mk.injEq] at harch_eq
    have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
    have hκ_inv : (κ w)⁻¹ = (1 / 4) * Real.exp (-g_arch w) := by
      dsimp only [κ]
      rw [Real.exp_neg]
      field_simp
    have hfloor_diff : ∀ {a b : ℝ}, ⌊a⌋ = ⌊b⌋ → |a - b| ≤ 1 := by
      intro a b hfl
      have ha1 := Int.floor_le a
      have ha2 := (Int.lt_floor_add_one a).le
      have hb1 := Int.floor_le b
      have hb2 := (Int.lt_floor_add_one b).le
      rw [hfl] at ha1 ha2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog_close :
        |Real.log ‖w.embedding (ξ_val p₁.1 p₁.2)‖ -
          Real.log ‖w.embedding (ξ_val p₂.1 p₂.2)‖| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      simp only [NumberField.InfinitePlace.norm_embedding_eq]
      have hd := hfloor_diff harch_eq.1
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Real.log (w (ξ_val p₁.1 p₁.2)) -
            κ w * Real.log (w (ξ_val p₂.1 p₂.2))| =
          |Real.log (w (ξ_val p₁.1 p₁.2)) - Real.log (w (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs
      rwa [hlhs] at hm
    have harg_close :
        |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
          Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      have hd := hfloor_diff harch_eq.2
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            κ w * Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| =
          |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs
      rwa [hlhs] at hm
    have hemb₁_ne : w.embedding (ξ_val p₁.1 p₁.2) ≠ 0 :=
      (map_ne_zero w.embedding).mpr hξ₁_ne
    have hemb₂_ne : w.embedding (ξ_val p₂.1 p₂.2) ≠ 0 :=
      (map_ne_zero w.embedding).mpr hξ₂_ne
    have hpolar := complex_polar_ratio_sub_one_le hemb₁_ne hemb₂_ne (hg_nn w) hlog_close harg_close
    have hratio_eq :
        (((p₁.2 : 𝓞 K) : K) *
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ))) /
          ((p₂.2 : 𝓞 K) : K) =
        (ξ_val p₁.1 p₁.2) / (ξ_val p₂.1 p₂.2) := by
      dsimp only [ξ_val]
      have hprod_div :
          (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) =
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ)) /
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₂.1 ℓ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        exact zpow_sub₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) _ _
      rw [hprod_div]
      have hΓ₂_ne : (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₂.1 ℓ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
        exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
      have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
      field_simp [hΓ₂_ne, hα₂_ne]
    rw [hratio_eq, ← NumberField.InfinitePlace.norm_embedding_eq, map_sub, map_div₀, map_one]
    exact hpolar
  have hpair_err :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ ℓ : Fin r_gen, |p_err p₁.1 ℓ - p_err p₂.1 ℓ| ≤ 1 / (μ : ℝ) := by
    intro p₁ p₂ hp₁ hp₂ ℓ
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have herr_eq : Φ_err p₁ ℓ = Φ_err p₂ ℓ :=
      congr_fun (congrArg (fun x => x.2.2) hΦ_eq) ℓ
    dsimp only [Φ_err] at herr_eq
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
    have ha1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₁.1 ℓ))
    have ha2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₁.1 ℓ))).le
    have hb1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₂.1 ℓ))
    have hb2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₂.1 ℓ))).le
    rw [herr_eq] at ha1 ha2
    have hdiff : |(μ : ℝ) * (p_err p₁.1 ℓ - p_err p₂.1 ℓ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hμ_pos] at hdiff
    rwa [le_div_iff₀' hμ_pos]
  have hfst_inj : Set.InjOn Prod.fst (Fiber : Set (ℕ × 𝓞 K)) := by
    intro p₁ hp₁ p₂ hp₂ hj_eq
    have hp₁F : p₁ ∈ Fiber := Finset.mem_coe.mp hp₁
    have hp₂F : p₂ ∈ Fiber := Finset.mem_coe.mp hp₂
    refine Prod.ext hj_eq ?_
    · by_contra hα_diff
      set Δα : 𝓞 K := p₁.2 - p₂.2
      have hΔ_ne : ((Δα : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (sub_ne_zero.mpr hα_diff)
      have hfin_le :
          (∏ᶠ v : NumberField.FinitePlace K, v ((Δα : 𝓞 K) : K)) ≤
            ∏ v ∈ S_fin, δ_fin v := by
        have hpt_S : ∀ v ∈ S_fin, v ((Δα : 𝓞 K) : K) ≤ δ_fin v := by
          intro v hv
          have hr := hpair_res hp₁F hp₂F v hv
          have hprod1 : (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) = 1 := by
            refine Finset.prod_eq_one fun ℓ _ => ?_
            rw [hj_eq, sub_self, zpow_zero]
          rw [hprod1, mul_one] at hr
          dsimp only [Δα]
          push_cast
          exact hr
        have hpt_all : ∀ v : NumberField.FinitePlace K, v ((Δα : 𝓞 K) : K) ≤ 1 := by
          intro v
          rw [← NumberField.FinitePlace.norm_embedding_eq,
            NumberField.RingOfIntegers.coe_eq_algebraMap]
          exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal Δα
        let U := S_fin ∪ (NumberField.FinitePlace.hasFiniteMulSupport hΔ_ne).toFinset
        have hfp :
            (∏ᶠ v : NumberField.FinitePlace K, v ((Δα : 𝓞 K) : K)) =
              ∏ v ∈ U, v ((Δα : 𝓞 K) : K) := by
          refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
          exact Finset.mem_coe.mpr (Finset.mem_union_right _
            ((Set.Finite.mem_toFinset _).mpr hv))
        rw [hfp]
        calc
          (∏ v ∈ U, v ((Δα : 𝓞 K) : K))
            ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) := by
              rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := S_fin))]
              have hsdiff_le : (∏ v ∈ U \ S_fin, v ((Δα : 𝓞 K) : K)) ≤ 1 :=
                Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) (fun v _ => hpt_all v)
              have hS_nn : 0 ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) :=
                Finset.prod_nonneg fun v _ => apply_nonneg v _
              nlinarith
          _ ≤ ∏ v ∈ S_fin, δ_fin v :=
              Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) hpt_S
      have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁F).1).2
      have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂F).1).2
      have harch_le :
          (∏ w : NumberField.InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult) ≤
            (2 * B_arch) ^ (Module.finrank ℚ K) *
              Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
        have hpt_w :
            ∀ w : NumberField.InfinitePlace K,
              w ((Δα : 𝓞 K) : K) ≤ (2 * B_arch) * Real.exp (-g_arch w) := by
          intro w
          by_cases hgw : 0 < g_arch w
          · have ha := hpair_arch hp₁F hp₂F w hgw
            have hprod1 : (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) = 1 := by
              refine Finset.prod_eq_one fun ℓ _ => ?_
              rw [hj_eq, sub_self, zpow_zero]
            rw [hprod1, mul_one] at ha
            have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
              NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
            have hwα₂ : w ((p₂.2 : 𝓞 K) : K) ≤ B_arch := (hw_bounds p₂.2 hα₂_mem w).2
            have heq : ((Δα : 𝓞 K) : K) =
                (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1) * ((p₂.2 : 𝓞 K) : K) := by
              dsimp only [Δα]
              push_cast
              field_simp [hα₂_ne]
            rw [heq, map_mul, mul_comm]
            calc
              w ((p₂.2 : 𝓞 K) : K) * w (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1)
                ≤ B_arch * Real.exp (-g_arch w) :=
                  mul_le_mul hwα₂ ha (apply_nonneg w _) (by positivity)
              _ ≤ (2 * B_arch) * Real.exp (-g_arch w) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · have hgw0 : g_arch w = 0 := le_antisymm (le_of_not_gt hgw) (hg_nn w)
            rw [hgw0, neg_zero, Real.exp_zero, mul_one]
            have hw1 := (hw_bounds p₁.2 hα₁_mem w).2
            have hw2 := (hw_bounds p₂.2 hα₂_mem w).2
            have hsub : ((Δα : 𝓞 K) : K) = ((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K)) := by
              dsimp only [Δα]
              push_cast
              ring
            rw [hsub]
            have htri :
                w (((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K))) ≤
                  w ((p₁.2 : 𝓞 K) : K) + w (-((p₂.2 : 𝓞 K) : K)) := w.val.add_le _ _
            have hneg : w (-((p₂.2 : 𝓞 K) : K)) = w ((p₂.2 : 𝓞 K) : K) := w.val.map_neg _
            linarith
        calc
          (∏ w : NumberField.InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult)
            ≤ ∏ w : NumberField.InfinitePlace K,
                ((2 * B_arch) ^ w.mult * Real.exp (-((w.mult : ℝ) * g_arch w))) := by
              refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
              have hp := pow_le_pow_left₀ (apply_nonneg w _) (hpt_w w) w.mult
              rw [mul_pow, ← Real.exp_nat_mul] at hp
              simpa [mul_neg] using hp
          _ = (2 * B_arch) ^ (Module.finrank ℚ K) *
                Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                NumberField.InfinitePlace.sum_mult_eq, ← Real.exp_sum, Finset.sum_neg_distrib]
      have hpf := NumberField.prod_abs_eq_one hΔ_ne
      have h1_le :
          (1 : ℝ) ≤
            (2 * B_arch) ^ (Module.finrank ℚ K) *
              Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) *
              ∏ v ∈ S_fin, δ_fin v := by
        have hm := mul_le_mul harch_le hfin_le
          (finprod_nonneg fun v => apply_nonneg v _)
          (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
        rwa [hpf] at hm
      have hδ_exp :
          (∏ v ∈ S_fin, δ_fin v) =
            Real.exp (-∑ v ∈ S_fin,
              (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun v _ => ?_
        dsimp only [δ_fin]
        have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast
            (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
        rw [← neg_mul, mul_comm (-(e_fin v : ℝ)), Real.exp_mul, Real.exp_log hN_pos,
          Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      rw [hδ_exp] at h1_le
      have h1_exp :
          (1 : ℝ) ≤ (2 * B_arch) ^ (Module.finrank ℚ K) * Real.exp (-G_tot) := by
        have hrw :
            (2 * B_arch) ^ (Module.finrank ℚ K) *
              Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) *
              Real.exp (-∑ v ∈ S_fin,
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            (2 * B_arch) ^ (Module.finrank ℚ K) * Real.exp (-G_tot) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [G_tot]
          ring
        rwa [hrw] at h1_le
      have hlog1 := Real.log_nonneg h1_exp
      rw [Real.log_mul (pow_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hlog1
      linarith [hG_gt]
  let Jset : Finset ℕ := Fiber.image Prod.fst
  have hJset_ne : Jset.Nonempty := hFiber_ne.image Prod.fst
  have hJset_sub : Jset ⊆ Finset.Icc 1 J := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hJset_card_eq : Jset.card = Fiber.card :=
    Finset.card_image_of_injOn hfst_inj
  have hJset_card_bound :
      (J : ℝ) * ((R_box : ℝ) ^ (Module.finrank ℚ K)) ≤
        (Jset.card : ℝ) *
          ((μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp G_tot) := by
    have h1 : (Domain.card : ℝ) ≤ (BucketSet.card : ℝ) * (Fiber.card : ℝ) := by
      exact_mod_cast hDom_le_mul
    rw [hDom_card, ← hJset_card_eq] at h1
    push_cast at h1
    calc
      (J : ℝ) * ((R_box : ℝ) ^ (Module.finrank ℚ K))
        ≤ (BucketSet.card : ℝ) * (Jset.card : ℝ) := h1
      _ = (Jset.card : ℝ) * (BucketSet.card : ℝ) := mul_comm _ _
      _ ≤ (Jset.card : ℝ) *
            ((μ : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
              Real.exp G_tot) :=
          mul_le_mul_of_nonneg_left hBucket_le (Nat.cast_nonneg _)
  let ρ_map : ℕ → 𝓞 K :=
    fun j => if hj : j ∈ Jset then ((Finset.mem_image.mp hj).choose).2 else 0
  have hpair_mem : ∀ {j : ℕ} (hj : j ∈ Jset), (j, ρ_map j) ∈ Fiber := by
    intro j hj
    dsimp only [ρ_map]
    simp only [hj, ↓reduceDIte]
    have hspec := (Finset.mem_image.mp hj).choose_spec
    have heq : (j, ((Finset.mem_image.mp hj).choose).2) = (Finset.mem_image.mp hj).choose :=
      Prod.ext hspec.2.symm rfl
    rw [heq]
    exact hspec.1
  refine ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_bound, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := hpair_mem hj
    exact hα_ne (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro j hj w
    have hp := hpair_mem hj
    exact (hw_bounds (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 w).2
  · intro j₁ hj₁ j₂ hj₂ ℓ
    exact hpair_err (hpair_mem hj₁) (hpair_mem hj₂) ℓ
  · intro j₁ hj₁ j₂ hj₂ v hv
    exact hpair_res (hpair_mem hj₁) (hpair_mem hj₂) v hv
  · intro j₁ hj₁ j₂ hj₂ w hgw
    exact hpair_arch (hpair_mem hj₁) (hpair_mem hj₂) w hgw

end NumberFieldSubexponentialAbc
