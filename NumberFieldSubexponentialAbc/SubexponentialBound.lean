module

public import NumberFieldSubexponentialAbc.ArcsAndPrimes
public import NumberFieldSubexponentialAbc.MinkowskiShellAndGenerators
import Mathlib.Algebra.FiniteSupport.Basic
/-!
# Unconditional Sub-Exponential `abc` Inequality over Arbitrary Algebraic Number Fields

This module completes the proof of an unconditional, explicit sub-exponential `abc` bound over an
arbitrary algebraic number field `K` (`[Field K] [NumberField K]`), breaking the standing
Győry–Yu (2006) / Győry (2008, 2022) exponential barrier `log⁺ h_K(x) ≪_K log rad_K(x)` over
general number fields:

1. **Unified Adelic Proximity Extraction (`extract_proximity_data`)**:
   Extracts finite-place ideal powers and archimedean proximity weights from the `S₃`-involution
   `y = x / (x - 1)` (`y - 1 = (x - 1)⁻¹`) and `z̃ = y ^ (h_K * w_K)`, capturing `Height.logHeight₁ x / d`
   up to `O_K(W̃)` while keeping `z̃` and all principal generators local units at every active finite
   place.
2. **Projective Tuple Height Bound (`logHeight_pastenPsi_le`)**:
   Combines the unit-balanced generator decomposition (`exists_generator_decomposition`),
   fractional-part bucket alignment (`exists_shell_pigeonhole`), and Fejér/Chebyshev arc selection
   (`exists_good_prime_and_arc_points`) to bound `Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)`.
3. **Quantitative & `ε`-Sub-Exponential `abc` Theorems over `K`**:
   - `number_field_abc_subexponential_quantitative`:
     `Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`
     for `W = max (logarithmicRadical x) 16`.
   - `number_field_abc_subexponential`:
     `∀ ε > 0, ∃ C > 0, ∀ x : K, x ≠ 0 → x ≠ 1 → absoluteLogHeight x ≤ C * Real.exp (ε * logarithmicRadical x)`.
   - `number_field_abc_triple_subexponential`:
     homogeneous `a + b = c` (`a, b, c ∈ K \ {0}`) projective height bound.
-/

set_option autoImplicit false

@[expose] public section

namespace NumberFieldSubexponentialAbc

open scoped Classical Finset BigOperators NumberField

/-! ## Section 1: Unified Adelic Proximity Extraction on `abcInvolution x` -/

/-- Elementary bound `Real.exp (1 / 7) ≤ 7 / 6` via `1 - 1 / 7 ≤ Real.exp (-1 / 7)`. -/
lemma exp_one_seventh_le : Real.exp (1 / 7 : ℝ) ≤ 7 / 6 := by
  have h1 : (6 / 7 : ℝ) ≤ Real.exp (-1 / 7 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 7 : ℝ)
    linarith
  have hmul : (6 / 7 : ℝ) * Real.exp (1 / 7 : ℝ) ≤ 1 := by
    calc
      (6 / 7 : ℝ) * Real.exp (1 / 7 : ℝ)
        ≤ Real.exp (-1 / 7 : ℝ) * Real.exp (1 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          norm_num
  linarith

/-- Non-archimedean geometric sum contraction: if `v y = 1`, then for every `M : ℕ`,
`v (y ^ M - 1) ≤ v (y - 1)`. -/
lemma finitePlace_pow_sub_one_le {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {y : K} (hvy : v y = 1) (M : ℕ) :
    v (y ^ M - 1) ≤ v (y - 1) := by
  have hsum_le : ∀ k : ℕ, v (∑ t ∈ Finset.range k, y ^ t) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (NumberField.FinitePlace.add_le v _ _).trans (max_le ih ?_)
      rw [map_pow, hvy, one_pow]
  have hgeom : (∑ t ∈ Finset.range M, y ^ t) * (y - 1) = y ^ M - 1 := geom_sum_mul y M
  rw [← hgeom, map_mul]
  calc
    v (∑ t ∈ Finset.range M, y ^ t) * v (y - 1)
      ≤ 1 * v (y - 1) := mul_le_mul_of_nonneg_right (hsum_le M) (apply_nonneg v _)
    _ = v (y - 1) := one_mul _

/-- Archimedean power proximity on `y = abcInvolution x`: if `1 ≤ M` and `(8 * M : ℝ) < w x`, then
`1 / 2 ≤ w (y ^ M)` and `w (y ^ M - 1) ≤ (8 * (M : ℝ)) / w x`. -/
lemma infinitePlace_involution_pow_sub_one_le {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) {x : K} (hx1 : x ≠ 1) {M : ℕ} (hM : 1 ≤ M)
    (hwx : 8 * (M : ℝ) < w x) :
    1 / 2 ≤ w ((abcInvolution x) ^ M) ∧
      w ((abcInvolution x) ^ M - 1) ≤ (8 * (M : ℝ)) / w x := by
  set y : K := abcInvolution x
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hwx_pos : 0 < w x := by linarith
  -- 1. Lower bound w (x - 1) ≥ (7 / 8) * w x
  have hwx1 : (7 / 8) * w x ≤ w (x - 1) := by
    have htri : w x ≤ w (x - 1) + w (1 : K) := by
      have h := w.val.add_le (x - 1) 1
      rwa [sub_add_cancel] at h
    rw [map_one] at htri
    linarith
  have hwx1_pos : 0 < w (x - 1) := by linarith
  -- 2. Bound w (y - 1) = (w (x - 1))⁻¹ ≤ (8 / 7) / w x < 1 / (7 * M)
  have hwy1_eq : w (y - 1) = (w (x - 1))⁻¹ := by
    dsimp only [y]
    rw [abcInvolution_sub_one hx1, map_inv₀]
  have hwy1_le : w (y - 1) ≤ (8 / 7) / w x := by
    rw [hwy1_eq, inv_le_comm₀ hwx1_pos (by positivity)]
    have : ((8 / 7) / w x)⁻¹ = (7 / 8) * w x := by field_simp [hwx_pos.ne']
    rwa [this]
  have hwy1_small : w (y - 1) ≤ 1 / (7 * (M : ℝ)) := by
    refine hwy1_le.trans ?_
    rw [div_le_div_iff₀ hwx_pos (by positivity)]
    linarith
  -- 3. Bound w y ≤ 1 + 1 / (7 * M), hence w (y ^ t) ≤ 7 / 6 for t < M
  have hwy_le : w y ≤ Real.exp (1 / (7 * (M : ℝ))) := by
    have htri : w y ≤ w (1 : K) + w (y - 1) := by
      have h := w.val.add_le 1 (y - 1)
      rwa [add_sub_cancel] at h
    rw [map_one] at htri
    have hexp := Real.add_one_le_exp (1 / (7 * (M : ℝ)))
    linarith
  have hwyt_le : ∀ t ∈ Finset.range M, w (y ^ t) ≤ 7 / 6 := by
    intro t ht
    have ht_lt : t < M := Finset.mem_range.mp ht
    rw [map_pow]
    calc
      (w y) ^ t
        ≤ (Real.exp (1 / (7 * (M : ℝ)))) ^ t :=
          pow_le_pow_left₀ (apply_nonneg w _) hwy_le t
      _ = Real.exp ((t : ℝ) / (7 * (M : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (1 / 7 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have ht_le : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast ht_lt.le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ ≤ 7 / 6 := exp_one_seventh_le
  -- 4. Geometric sum w (y ^ M - 1) ≤ (4 / 3) * M / w x
  have hgeom : (∑ t ∈ Finset.range M, y ^ t) * (y - 1) = y ^ M - 1 := geom_sum_mul y M
  have hw_sum : w (∑ t ∈ Finset.range M, y ^ t) ≤ (M : ℝ) * (7 / 6) := by
    calc
      w (∑ t ∈ Finset.range M, y ^ t)
        ≤ ∑ t ∈ Finset.range M, w (y ^ t) := by
          rw [← NumberField.InfinitePlace.norm_embedding_eq, map_sum]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun t _ => NumberField.InfinitePlace.norm_embedding_eq w _
      _ ≤ ∑ _t ∈ Finset.range M, (7 / 6 : ℝ) := Finset.sum_le_sum hwyt_le
      _ = (M : ℝ) * (7 / 6) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hw_pow_sub : w (y ^ M - 1) ≤ (4 / 3) * (M : ℝ) / w x := by
    rw [← hgeom, map_mul]
    calc
      w (∑ t ∈ Finset.range M, y ^ t) * w (y - 1)
        ≤ ((M : ℝ) * (7 / 6)) * ((8 / 7) / w x) :=
          mul_le_mul hw_sum hwy1_le (apply_nonneg w _) (by positivity)
      _ = (4 / 3) * (M : ℝ) / w x := by ring
  refine ⟨?_, ?_⟩
  · have h1_6 : w (y ^ M - 1) ≤ 1 / 6 := by
      refine hw_pow_sub.trans ?_
      rw [div_le_iff₀ hwx_pos]
      linarith
    have htri : w (1 : K) ≤ w (y ^ M) + w (-(y ^ M - 1)) := by
      have h := w.val.add_le (y ^ M) (-(y ^ M - 1))
      have heq : y ^ M + -(y ^ M - 1) = 1 := by ring
      rwa [heq] at h
    have hneg : w (-(y ^ M - 1)) = w (y ^ M - 1) := w.val.map_neg _
    rw [map_one, hneg] at htri
    linarith
  · refine hw_pow_sub.trans ?_
    rw [div_le_div_iff₀ hwx_pos hwx_pos]
    nlinarith

/-- **Unified Adelic Proximity Extraction Theorem**:
For any `x ∈ K \ {0, 1}`, scale `d ≥ 1`, and radical bound `logarithmicRadical x ≤ W`, extracts
finite-place exponents `e_fin : FinitePlace K → ℕ` on an active subset `S_fin` and archimedean
weights `g_arch : InfinitePlace K → ℝ` such that `z_tilde = (abcInvolution x) ^ fieldExponent K`
satisfies both finite and infinite `q`-adic proximity to `1` for all `q ≤ d`, while the total
proximity `G_tot` captures `Height.logHeight₁ x / d` from above and up to
`[K : ℚ] * W + [K : ℚ] * log (8 * fieldExponent K)` from below. -/
theorem extract_proximity_data {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    {W : ℝ} (hW_rad : logarithmicRadical x ≤ W)
    {d : ℕ} (hd : 1 ≤ d) :
    let z_tilde : K := (abcInvolution x) ^ (fieldExponent K)
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    ∃ (S_fin : Finset (NumberField.FinitePlace K))
      (e_fin : NumberField.FinitePlace K → ℕ)
      (g_arch : NumberField.InfinitePlace K → ℝ),
      let δ_fin : NumberField.FinitePlace K → ℝ :=
        fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
      let G_tot : ℝ :=
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
      (∀ v ∈ S_fin, (1 : ℝ) < v x) ∧
      (∀ v ∈ S_fin, 1 ≤ e_fin v) ∧
      (∀ v ∈ S_fin, 0 < δ_fin v ∧ δ_fin v ≤ 1) ∧
      (∑ v ∈ S_fin, Real.log ((δ_fin v)⁻¹)) =
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ∧
      (∀ v ∈ S_fin, ∀ q : ℕ, q ≤ d → v (z_tilde - 1) ≤ (δ_fin v) ^ q) ∧
      (∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w) ∧
      (∀ w : NumberField.InfinitePlace K, 0 < g_arch w →
        1 / 2 ≤ w z_tilde ∧ w z_tilde ≤ 2 ∧
          ∀ q : ℕ, q ≤ d → w (z_tilde - 1) ≤ Real.exp (-(q : ℝ) * g_arch w)) ∧
      Height.logHeight₁ x / (d : ℝ) - n_K * W -
          n_K * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot ∧
      G_tot ≤ Height.logHeight₁ x / (d : ℝ) := by
  intro z_tilde n_K
  set y : K := abcInvolution x
  set M_K : ℕ := fieldExponent K
  have hM_pos : 1 ≤ M_K := fieldExponent_pos K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- 1. Fractional ideal valuation decomposition of x = a_x / b_x
  obtain ⟨a_x, b_x, hb_mem, hx_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb_ne : b_x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hx_div : x = (a_x : K) / (b_x : K) := by
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hx_eq.symm
  have ha_ne : a_x ≠ 0 := by
    intro ha0
    apply hx0
    rw [hx_div, ha0]
    simp
  let m_a : NumberField.FinitePlace K → ℕ :=
    fun v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {a_x})
  let m_b : NumberField.FinitePlace K → ℕ :=
    fun v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {b_x})
  let k_v : NumberField.FinitePlace K → ℕ := fun v => m_b v - m_a v
  let e_fin : NumberField.FinitePlace K → ℕ := fun v => (k_v v) / d
  let S_fin : Finset (NumberField.FinitePlace K) :=
    (abcFinSupport x hx0 hx1).filter fun v => (1 : ℝ) < v x ∧ 1 ≤ e_fin v
  let g_arch : NumberField.InfinitePlace K → ℝ :=
    fun w => max 0 (Real.log (w x / (8 * (M_K : ℝ))) / (d : ℝ))
  -- Exact valuation formula v x = N(v) ^ (m_b v - m_a v) in ℝ
  have hvx_zpow : ∀ v : NumberField.FinitePlace K,
      v x = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((m_b v : ℤ) - (m_a v : ℤ)) := by
    intro v
    have hma := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v ha_ne
    have hmb := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v hb_ne
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast
        (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    have hva : v (a_x : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_a v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_a v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_a v)).ne']
      exact hma
    have hvb : v (b_x : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_b v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_b v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_b v)).ne']
      exact hmb
    rw [hx_div, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
    congr 1
    ring
  have hvx_gt_iff : ∀ v : NumberField.FinitePlace K,
      (1 : ℝ) < v x → v x = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v v) ∧
        Real.posLog (v x) = (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v hvx
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hmb_gt : m_a v < m_b v := by
      by_contra hle
      have hnonpos : (m_b v : ℤ) - (m_a v : ℤ) ≤ 0 := by omega
      have hle1 : v x ≤ 1 := by
        rw [hvx_zpow v]
        exact zpow_le_one_of_nonpos₀ hN_gt1.le hnonpos
      linarith
    have hk_eq : ((m_b v : ℤ) - (m_a v : ℤ)) = (k_v v : ℤ) := by
      dsimp only [k_v]
      omega
    have hv_pow : v x = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v v) := by
      rw [hvx_zpow v, hk_eq, zpow_natCast]
    refine ⟨hv_pow, ?_⟩
    rw [Real.posLog_eq_log_max_one (apply_nonneg v x), max_eq_right hvx.le, hv_pow, Real.log_pow]
  -- Package outputs and verify each property
  let δ_fin : NumberField.FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let G_tot : ℝ :=
    (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
  refine ⟨S_fin, e_fin, g_arch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_filter.mp hv).2.1
  · intro v hv
    exact (Finset.mem_filter.mp hv).2.2
  · intro v _
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    refine ⟨by dsimp only [δ_fin]; positivity, ?_⟩
    dsimp only [δ_fin]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hN_gt1.le)
  · refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [δ_fin]
    rw [inv_inv, Real.log_pow]
  · -- Finite-place q-adic proximity for q ≤ d
    intro v hv q hqd
    have hvx : (1 : ℝ) < v x := (Finset.mem_filter.mp hv).2.1
    have hv1 : v (1 : K) = 1 := map_one v
    have hvx_le : v x ≤ v (x - 1) := by
      have h := NumberField.FinitePlace.add_le v (x - 1) 1
      rw [sub_add_cancel, hv1] at h
      rcases le_max_iff.mp h with h1 | h2
      · exact h1
      · linarith
    have hvsub_le : v (x - 1) ≤ v x := by
      have h := NumberField.FinitePlace.add_le v x (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvx.le).le
    have hv_eq : v (x - 1) = v x := le_antisymm hvsub_le hvx_le
    have hvy1 : v y = 1 := by
      dsimp only [y, abcInvolution]
      rw [map_div₀, hv_eq, div_self (zero_lt_one.trans hvx).ne']
    have hpow := finitePlace_pow_sub_one_le v hvy1 M_K
    have hvy_sub : v (y - 1) = (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v v))⁻¹ := by
      dsimp only [y]
      rw [abcInvolution_sub_one hx1, map_inv₀, hv_eq, (hvx_gt_iff v hvx).1]
    have hqe_le : e_fin v * q ≤ k_v v := by
      dsimp only [e_fin]
      calc
        (k_v v / d) * q ≤ (k_v v / d) * d := Nat.mul_le_mul_left _ hqd
        _ = d * (k_v v / d) := mul_comm _ _
        _ ≤ k_v v := Nat.mul_div_le (k_v v) d
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    calc
      v (z_tilde - 1) ≤ v (y - 1) := hpow
      _ = (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v v))⁻¹ := hvy_sub
      _ ≤ (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v * q))⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          exact pow_le_pow_right₀ hN_gt1.le hqe_le
      _ = (δ_fin v) ^ q := by
          dsimp only [δ_fin]
          rw [pow_mul, inv_pow]
  · intro w
    exact le_max_left 0 _
  · -- Active archimedean proximity
    intro w hgw
    have hlog_pos : 0 < Real.log (w x / (8 * (M_K : ℝ))) / (d : ℝ) := by
      dsimp only [g_arch] at hgw
      by_contra hle
      have hmax : max (0 : ℝ) (Real.log (w x / (8 * (M_K : ℝ))) / (d : ℝ)) = 0 :=
        max_eq_left (not_lt.mp hle)
      linarith
    have hgw_eq : g_arch w = Real.log (w x / (8 * (M_K : ℝ))) / (d : ℝ) :=
      max_eq_right hlog_pos.le
    have hdiv_gt1 : 1 < w x / (8 * (M_K : ℝ)) := by
      have hl : 0 < Real.log (w x / (8 * (M_K : ℝ))) :=
        (div_pos_iff_of_pos_right hd_pos).mp hlog_pos
      by_contra hle
      have hwx_nn : 0 ≤ w x / (8 * (M_K : ℝ)) := div_nonneg (apply_nonneg w x) (by positivity)
      exact not_le_of_gt hl (Real.log_nonpos hwx_nn (not_lt.mp hle))
    have hwx_gt : 8 * (M_K : ℝ) < w x := by
      rwa [one_lt_div (by positivity)] at hdiv_gt1
    obtain ⟨hw_half, hw_sub⟩ := infinitePlace_involution_pow_sub_one_le w hx1 hM_pos hwx_gt
    have hw_sub_le1 : w (z_tilde - 1) ≤ 1 := by
      refine hw_sub.trans ?_
      rw [div_le_one (by linarith)]
      linarith
    have hw_le2 : w z_tilde ≤ 2 := by
      have htri : w z_tilde ≤ w (1 : K) + w (z_tilde - 1) := by
        have h := w.val.add_le 1 (z_tilde - 1)
        rwa [add_sub_cancel] at h
      rw [map_one] at htri
      linarith
    refine ⟨hw_half, hw_le2, ?_⟩
    intro q hqd
    have hexp_d : (8 * (M_K : ℝ)) / w x = Real.exp (-(d : ℝ) * g_arch w) := by
      rw [hgw_eq]
      have hmul : -(d : ℝ) * (Real.log (w x / (8 * (M_K : ℝ))) / (d : ℝ)) =
          -Real.log (w x / (8 * (M_K : ℝ))) := by
        field_simp [hd_pos.ne']
      rw [hmul, Real.exp_neg, Real.exp_log (by linarith), inv_div]
    calc
      w (z_tilde - 1) ≤ (8 * (M_K : ℝ)) / w x := hw_sub
      _ = Real.exp (-(d : ℝ) * g_arch w) := hexp_d
      _ ≤ Real.exp (-(q : ℝ) * g_arch w) := by
          apply Real.exp_le_exp.mpr
          have hq_le : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
          nlinarith [hlog_pos.le]
  · -- Lower bound on G_tot
    have hHx :
        Height.logHeight₁ x =
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) +
            ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v x) :=
      NumberField.logHeight₁_eq x
    -- Express finite-place posLog sum over abcFinSupport x hx0 hx1
    have hfin_supp :
        (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v x)) =
          ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      refine Finset.mem_coe.mpr ((mem_abcFinSupport_iff hx0 hx1 v).mpr (Or.inl ?_))
      intro hv1
      apply hv
      rw [hv1, Real.posLog_one]
    -- Finite-place lower bound
    have hfin_low :
        (∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x)) / (d : ℝ) - n_K * W ≤
          ∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hsub_S : S_fin ⊆ abcFinSupport x hx0 hx1 := Finset.filter_subset _ _
      have hext :
          (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            ∑ v ∈ abcFinSupport x hx0 hx1,
              (if v ∈ S_fin then
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              else 0) := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun hv => ⟨hsub_S hv, hv⟩, fun h => h.2⟩
      rw [hext, Finset.sum_div]
      have hrad_le :
          (∑ v ∈ abcFinSupport x hx0 hx1,
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ n_K * W := by
        rw [← finrank_mul_logarithmicRadical_eq hx0 hx1]
        exact mul_le_mul_of_nonneg_left hW_rad (finrank_rat_cast_pos K).le
      suffices hpt :
          ∀ v ∈ abcFinSupport x hx0 hx1,
            Real.posLog (v x) / (d : ℝ) -
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
              if v ∈ S_fin then
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              else 0 by
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib] at hsum_pt
        linarith
      intro v hv
      have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      by_cases hvS : v ∈ S_fin
      · simp only [hvS, ↓reduceIte]
        have hvx : (1 : ℝ) < v x := (Finset.mem_filter.mp hvS).2.1
        rw [(hvx_gt_iff v hvx).2]
        have hdiv_lt : (k_v v : ℝ) / (d : ℝ) - 1 ≤ (e_fin v : ℝ) := by
          dsimp only [e_fin]
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          have hnat : k_v v < d * (k_v v / d + 1) := by
            have h1 := Nat.div_add_mod (k_v v) d
            have h2 := Nat.mod_lt (k_v v) (zero_lt_one.trans_le hd)
            nlinarith
          have hcast : (k_v v : ℝ) ≤ ((k_v v / d : ℕ) + 1) * (d : ℝ) := by
            have hc : (k_v v : ℝ) < (d : ℝ) * ((k_v v / d : ℕ) + 1) := by exact_mod_cast hnat
            linarith
          linarith
        have hm := mul_le_mul_of_nonneg_right hdiv_lt hlogN_nn
        have hrw :
            (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) -
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
            ((k_v v : ℝ) / (d : ℝ) - 1) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          ring
        rwa [hrw]
      · simp only [hvS, ↓reduceIte]
        by_cases hvx : (1 : ℝ) < v x
        · have he0 : e_fin v = 0 := by
            by_contra hne
            have hge1 : 1 ≤ e_fin v := Nat.one_le_iff_ne_zero.mpr hne
            exact hvS (Finset.mem_filter.mpr ⟨hv, hvx, hge1⟩)
          have hk_lt : k_v v < d := Nat.div_eq_zero_iff.mp he0 |>.resolve_left (by omega)
          have hk_le : (k_v v : ℝ) / (d : ℝ) ≤ 1 := by
            rw [div_le_one hd_pos]
            exact_mod_cast hk_lt.le
          rw [(hvx_gt_iff v hvx).2]
          have hm := mul_le_mul_of_nonneg_right hk_le hlogN_nn
          have hrw :
              (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
                ((k_v v : ℝ) / (d : ℝ)) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
            ring
          rw [hrw]
          linarith
        · have hpos0 : Real.posLog (v x) = 0 := by
            rw [Real.posLog_eq_log_max_one (apply_nonneg v x), max_eq_left (by linarith), Real.log_one]
          rw [hpos0, zero_div]
          linarith
    -- Infinite-place lower bound
    have harch_low :
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) / (d : ℝ) -
            n_K * Real.log (8 * (M_K : ℝ)) ≤
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w := by
      have hlog8M_pos : 0 < Real.log (8 * (M_K : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (M_K : ℝ) := Nat.one_le_cast.mpr hM_pos
        exact Real.log_pos (by linarith)
      have hpt :
          ∀ w : NumberField.InfinitePlace K,
            (w.mult : ℝ) * (Real.posLog (w x) / (d : ℝ)) -
                (w.mult : ℝ) * Real.log (8 * (M_K : ℝ)) ≤
              (w.mult : ℝ) * g_arch w := by
        intro w
        have hmult_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
        suffices h1 : Real.posLog (w x) / (d : ℝ) - Real.log (8 * (M_K : ℝ)) ≤ g_arch w by
          have hm := mul_le_mul_of_nonneg_left h1 hmult_nn
          linarith
        by_cases hwx1 : 1 < w x
        · have hwx_pos : 0 < w x := zero_lt_one.trans hwx1
          rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_eq_right hwx1.le]
          have h2 :
              Real.log (w x) / (d : ℝ) - Real.log (8 * (M_K : ℝ)) / (d : ℝ) ≤ g_arch w := by
            have hrw :
                Real.log (w x) / (d : ℝ) - Real.log (8 * (M_K : ℝ)) / (d : ℝ) =
                  Real.log (w x / (8 * (M_K : ℝ))) / (d : ℝ) := by
              rw [Real.log_div hwx_pos.ne' (by positivity), sub_div]
            rw [hrw]
            exact le_max_right 0 _
          have h3 : Real.log (8 * (M_K : ℝ)) / (d : ℝ) ≤ Real.log (8 * (M_K : ℝ)) :=
            div_le_self hlog8M_pos.le hd_ge1
          linarith
        · have hpos0 : Real.posLog (w x) = 0 := by
            rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_eq_left (by linarith), Real.log_one]
          rw [hpos0, zero_div]
          have h0 : 0 ≤ g_arch w := le_max_left 0 _
          linarith
      have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun (w : NumberField.InfinitePlace K) _ => hpt w
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_pt
      have hsum_mult : (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) = n_K := by
        dsimp only [n_K]
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
      have hsum_div :
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * (Real.posLog (w x) / (d : ℝ))) =
            (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) / (d : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => (mul_div_assoc _ _ _).symm
      rw [hsum_mult, hsum_div] at hsum_pt
      exact hsum_pt
    dsimp only [G_tot, M_K] at harch_low ⊢
    rw [hHx, hfin_supp, add_div]
    linarith
  · -- Upper bound on G_tot ≤ Height.logHeight₁ x / d
    have hHx :
        Height.logHeight₁ x =
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) +
            ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v x) :=
      NumberField.logHeight₁_eq x
    have hfin_supp :
        (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v x)) =
          ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      refine Finset.mem_coe.mpr ((mem_abcFinSupport_iff hx0 hx1 v).mpr (Or.inl ?_))
      intro hv1
      apply hv
      rw [hv1, Real.posLog_one]
    have hfin_up :
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x)) / (d : ℝ) := by
      rw [Finset.sum_div]
      calc
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          ≤ ∑ v ∈ S_fin, Real.posLog (v x) / (d : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvx : (1 : ℝ) < v x := (Finset.mem_filter.mp hv).2.1
              rw [(hvx_gt_iff v hvx).2]
              have he_le : (e_fin v : ℝ) ≤ (k_v v : ℝ) / (d : ℝ) := by
                dsimp only [e_fin]
                rw [le_div_iff₀ hd_pos]
                have hnat : (k_v v / d) * d ≤ k_v v := by
                  rw [mul_comm]
                  exact Nat.mul_div_le _ _
                exact_mod_cast hnat
              have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
                Real.log_nonneg (by
                  exact_mod_cast
                    (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
              have hm := mul_le_mul_of_nonneg_right he_le hlogN_nn
              rwa [div_mul_eq_mul_div] at hm
        _ ≤ ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ =>
                div_nonneg Real.posLog_nonneg hd_pos.le
    have harch_up :
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) ≤
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) / (d : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      dsimp only [g_arch]
      refine max_le (div_nonneg Real.posLog_nonneg hd_pos.le) ?_
      by_cases hwx : w x ≤ 1
      · have hle1 : w x / (8 * (M_K : ℝ)) ≤ 1 := by
          rw [div_le_one (by have h1 : (1 : ℝ) ≤ (M_K : ℝ) := Nat.one_le_cast.mpr hM_pos; linarith)]
          have : (1 : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast hM_pos
          linarith
        have hnp : Real.log (w x / (8 * (M_K : ℝ))) ≤ 0 :=
          Real.log_nonpos (div_nonneg (apply_nonneg w x) (by positivity)) hle1
        exact (div_nonpos_of_nonpos_of_nonneg hnp hd_pos.le).trans
          (div_nonneg Real.posLog_nonneg hd_pos.le)
      · push Not at hwx
        rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_eq_right hwx.le]
        refine div_le_div_of_nonneg_right ?_ hd_pos.le
        refine Real.log_le_log (div_pos (zero_lt_one.trans hwx) (by positivity)) ?_
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast hM_pos
        nlinarith
    rw [hHx, hfin_supp, add_div]
    linarith

/-! ## Section 2: Active Log-Norm Bound & Step 7 Projective Tuple Height Upper Bound -/

/-- For every nonzero element `γ ∈ K` and infinite place `w : InfinitePlace K`,
`|Real.log (w γ)| ≤ Height.logHeight₁ γ`. -/
lemma abs_log_infinitePlace_le_logHeight₁ {K : Type*} [Field K] [NumberField K]
    {γ : K} (hγ : γ ≠ 0) (w : NumberField.InfinitePlace K) :
    |Real.log (w γ)| ≤ Height.logHeight₁ γ := by
  have hpos_le : ∀ {z : K}, 1 ≤ w z → Real.log (w z) ≤ Height.logHeight₁ z := by
    intro z hwz
    rw [NumberField.logHeight₁_eq z]
    have hfin_nn : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v z) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    have hsingle :
        (w.mult : ℝ) * Real.posLog (w z) ≤
          ∑ u : NumberField.InfinitePlace K, (u.mult : ℝ) * Real.posLog (u z) :=
      Finset.single_le_sum
        (f := fun u : NumberField.InfinitePlace K => (u.mult : ℝ) * Real.posLog (u z))
        (fun u _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
    have hmult1 : (1 : ℝ) ≤ (w.mult : ℝ) :=
      Nat.one_le_cast.mpr NumberField.InfinitePlace.mult_pos
    have hpos_eq : Real.posLog (w z) = Real.log (w z) := by
      rw [Real.posLog_eq_log_max_one (apply_nonneg w z), max_eq_right hwz]
    have hlog_nn : 0 ≤ Real.log (w z) := Real.log_nonneg hwz
    have h1 : Real.log (w z) ≤ (w.mult : ℝ) * Real.posLog (w z) := by
      rw [hpos_eq]
      nlinarith
    linarith
  have hw_pos : 0 < w γ := NumberField.InfinitePlace.pos_iff.mpr hγ
  rcases le_or_gt 1 (w γ) with hge1 | hlt1
  · rw [abs_of_nonneg (Real.log_nonneg hge1)]
    exact hpos_le hge1
  · have hlog_neg : Real.log (w γ) ≤ 0 := Real.log_nonpos hw_pos.le hlt1.le
    rw [abs_of_nonpos hlog_neg, ← Real.log_inv, ← map_inv₀]
    have hinv_ge1 : 1 ≤ w (γ⁻¹) := by
      rw [map_inv₀]
      exact one_le_inv₀ hw_pos |>.mpr hlt1.le
    exact (hpos_le hinv_ge1).trans_eq (Height.logHeight₁_inv γ)

/-- Log of an infinite place evaluated on a `zpow` product of nonzero algebraic integers. -/
lemma log_infinitePlace_prod_zpow {K : Type*} [Field K] [NumberField K]
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    (w : NumberField.InfinitePlace K) (c : Fin r_gen → ℤ) :
    Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (c ℓ))) =
      ∑ ℓ : Fin r_gen, (c ℓ : ℝ) * Real.log (w ((g ℓ : 𝓞 K) : K)) := by
  rw [map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_zpow₀, Real.log_zpow]
  · intro ℓ _
    refine (NumberField.InfinitePlace.pos_iff.mpr ?_).ne'
    exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))

/-- Uniform `H`-independent archimedean log-magnitude bound on `∏ ℓ, g_ℓ ^ (f j ℓ)` at active
infinite places (`1 / 2 ≤ w z_tilde ≤ 2`), supplying hypothesis `hL_log` of
`exists_shell_pigeonhole`. -/
lemma active_log_generator_prod_le {K : Type*} [Field K] [NumberField K]
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    (e : Fin r_gen → ℤ) {z_tilde : K}
    (hz_prod : z_tilde = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ))
    {A : ℕ} (hA : 0 < A) (f : ℕ → Fin r_gen → ℤ) (p_err : ℕ → Fin r_gen → ℝ)
    (hfp : ∀ (j : ℕ) (ℓ : Fin r_gen),
      (f j ℓ : ℝ) = (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j ℓ)
    (hp_abs : ∀ j ∈ Finset.Icc 1 (A / 4), ∀ ℓ : Fin r_gen, |p_err j ℓ| ≤ 1 / 2)
    {B_g : ℝ} (hB_g : (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤ B_g)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (A / 4))
    {w : NumberField.InfinitePlace K} (hw_lo : 1 / 2 ≤ w z_tilde) (hw_hi : w z_tilde ≤ 2) :
    |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)))| ≤ 1 + B_g := by
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.add_one_le_exp 1
    linarith
  have hlog_z : |Real.log (w z_tilde)| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (by norm_num) hw_lo
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
      linarith
    · exact (Real.log_le_log (by linarith) hw_hi).trans hlog2_le1
  rw [log_infinitePlace_prod_zpow g hg_ne w (f j)]
  have hz_log :
      Real.log (w z_tilde) = ∑ ℓ : Fin r_gen, (e ℓ : ℝ) * Real.log (w ((g ℓ : 𝓞 K) : K)) := by
    rw [hz_prod, log_infinitePlace_prod_zpow g hg_ne w e]
  have hdecomp :
      (∑ ℓ : Fin r_gen, (f j ℓ : ℝ) * Real.log (w ((g ℓ : 𝓞 K) : K))) =
        ((j : ℝ) / (A : ℝ)) * Real.log (w z_tilde) +
          ∑ ℓ : Fin r_gen, p_err j ℓ * Real.log (w ((g ℓ : 𝓞 K) : K)) := by
    rw [hz_log, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hfp j ℓ]
    ring
  rw [hdecomp]
  have hj_bounds := Finset.mem_Icc.mp hj
  have hjA_le1 : |(j : ℝ) / (A : ℝ)| ≤ 1 := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hj_le_A : j ≤ A := hj_bounds.2.trans (Nat.div_le_self A 4)
    rw [abs_of_nonneg (by positivity), div_le_one hA_pos]
    exact_mod_cast hj_le_A
  have hterm1 : |((j : ℝ) / (A : ℝ)) * Real.log (w z_tilde)| ≤ 1 := by
    rw [abs_mul]
    calc
      |(j : ℝ) / (A : ℝ)| * |Real.log (w z_tilde)| ≤ 1 * 1 :=
        mul_le_mul hjA_le1 hlog_z (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hterm2 :
      |∑ ℓ : Fin r_gen, p_err j ℓ * Real.log (w ((g ℓ : 𝓞 K) : K))| ≤ B_g := by
    calc
      |∑ ℓ : Fin r_gen, p_err j ℓ * Real.log (w ((g ℓ : 𝓞 K) : K))|
        ≤ ∑ ℓ : Fin r_gen, |p_err j ℓ * Real.log (w ((g ℓ : 𝓞 K) : K))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [abs_mul]
          have hp := hp_abs j hj ℓ
          have hg_log := abs_log_infinitePlace_le_logHeight₁
            (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) w
          have hnn := Height.zero_le_logHeight₁ ((g ℓ : 𝓞 K) : K)
          nlinarith [abs_nonneg (Real.log (w ((g ℓ : 𝓞 K) : K)))]
      _ ≤ B_g := hB_g
  calc
    |((j : ℝ) / (A : ℝ)) * Real.log (w z_tilde) +
        ∑ ℓ : Fin r_gen, p_err j ℓ * Real.log (w ((g ℓ : 𝓞 K) : K))|
      ≤ |((j : ℝ) / (A : ℝ)) * Real.log (w z_tilde)| +
          |∑ ℓ : Fin r_gen, p_err j ℓ * Real.log (w ((g ℓ : 𝓞 K) : K))| := abs_add_le _ _
    _ ≤ 1 + B_g := add_le_add hterm1 hterm2

/-- Projective tuple height bound for a single generator power family `s ↦ γ ^ (n s)` when
`∀ s, (n s).natAbs ≤ B`. -/
lemma logHeight_zpow_tuple_le {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [Nonempty ι] {γ : K} (hγ : γ ≠ 0)
    (n : ι → ℤ) {B : ℕ} (hB : ∀ s : ι, (n s).natAbs ≤ B) :
    Height.logHeight (fun s : ι => γ ^ (n s)) ≤ (2 * B : ℝ) * Height.logHeight₁ γ := by
  let c : K := γ ^ B
  have hc : c ≠ 0 := pow_ne_zero B hγ
  rw [← Height.logHeight_smul_eq_logHeight _ hc]
  let u : Fin (2 * B + 1) → K := fun r => γ ^ r.val
  have hk_lt : ∀ s : ι, (n s + (B : ℤ)).toNat < 2 * B + 1 := by
    intro s
    have habs : |(n s : ℤ)| ≤ (B : ℤ) := by
      have h1 : ((n s).natAbs : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr (hB s)
      rwa [Int.natCast_natAbs] at h1
    have hbounds := abs_le.mp habs
    omega
  let k : ι → Fin (2 * B + 1) := fun s => ⟨(n s + (B : ℤ)).toNat, hk_lt s⟩
  have hcomp : (c • fun s : ι => γ ^ (n s)) = u ∘ k := by
    ext s
    dsimp only [c, u, k, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    have habs : |(n s : ℤ)| ≤ (B : ℤ) := by
      have h1 : ((n s).natAbs : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr (hB s)
      rwa [Int.natCast_natAbs] at h1
    have hnn : 0 ≤ n s + (B : ℤ) := by linarith [(abs_le.mp habs).1]
    rw [← zpow_natCast γ B, ← zpow_add₀ hγ, ← zpow_natCast γ (n s + (B : ℤ)).toNat]
    congr 1
    omega
  rw [hcomp]
  refine (Height.logHeight_comp_le k u).trans ?_
  -- Compute Height.mulHeight u = (Height.mulHeight₁ γ) ^ (2 * B)
  have hu_ne : u ≠ 0 := by
    refine Function.ne_iff.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
    simp [u]
  have hiSup_pow :
      ∀ (φ : AbsoluteValue K ℝ),
        (⨆ r : Fin (2 * B + 1), φ (u r)) = (max (φ γ) 1) ^ (2 * B) := by
    intro φ
    apply le_antisymm
    · refine ciSup_le fun r => ?_
      dsimp only [u]
      rw [map_pow]
      have hle_max : φ γ ≤ max (φ γ) 1 := le_max_left _ _
      have h1_max : 1 ≤ max (φ γ) 1 := le_max_right _ _
      exact (pow_le_pow_left₀ (φ.nonneg γ) hle_max r.val).trans
        (pow_le_pow_right₀ h1_max (Nat.le_of_lt_succ r.isLt))
    · rcases le_or_gt (φ γ) 1 with hle1 | hgt1
      · rw [max_eq_right hle1, one_pow]
        refine Finite.le_ciSup_of_le (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * B + 1)) ?_
        dsimp only [u]
        rw [pow_zero, map_one]
      · rw [max_eq_left hgt1.le]
        refine Finite.le_ciSup_of_le (⟨2 * B, Nat.lt_succ_self _⟩ : Fin (2 * B + 1)) ?_
        dsimp only [u]
        rw [map_pow]
  have hmul_eq : Height.mulHeight u = (Height.mulHeight₁ γ) ^ (2 * B) := by
    rw [NumberField.mulHeight_eq hu_ne, NumberField.mulHeight₁_eq γ]
    have harch :
        (∏ w : NumberField.InfinitePlace K, (⨆ r : Fin (2 * B + 1), w (u r)) ^ w.mult) =
          (∏ w : NumberField.InfinitePlace K, (max (w γ) 1) ^ w.mult) ^ (2 * B) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hs : (⨆ r : Fin (2 * B + 1), w (u r)) = (max (w γ) 1) ^ (2 * B) :=
        hiSup_pow w.val
      rw [hs, ← pow_mul, mul_comm (2 * B), pow_mul]
    have hsupp :
        (fun v : NumberField.FinitePlace K => max (v γ) 1).HasFiniteMulSupport := by
      refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport hγ) fun v hv => ?_
      rw [Function.mem_mulSupport] at hv ⊢
      intro hv1
      apply hv
      rw [hv1, max_self]
    have hfin :
        (∏ᶠ v : NumberField.FinitePlace K, ⨆ r : Fin (2 * B + 1), v (u r)) =
          (∏ᶠ v : NumberField.FinitePlace K, max (v γ) 1) ^ (2 * B) := by
      have hcongr :
          (fun v : NumberField.FinitePlace K => ⨆ r : Fin (2 * B + 1), v (u r)) =
            (fun v : NumberField.FinitePlace K => (max (v γ) 1) ^ (2 * B)) := by
        ext v
        simpa only [NumberField.FinitePlace.coe_apply] using hiSup_pow v.val
      rw [hcongr, finprod_pow hsupp]
    rw [harch, hfin, ← mul_pow]
  rw [Height.logHeight_eq_log_mulHeight, hmul_eq, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    ← Height.logHeight₁_eq_log_mulHeight₁]

/-- **Step 7 Projective Tuple Height Upper Bound**:
Bounds `Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)` across `PastenCol m q v_vec` in terms of
the generator heights `Height.logHeight₁ (g ℓ : K)` using arc alignment (`hv_approx`) and
fractional-part bucket alignment (`hp_diff`). -/
theorem logHeight_pastenPsi_le {K : Type*} [Field K] [NumberField K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {A μ : ℕ} (hA : 0 < A) (hμ : 1 ≤ μ)
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    (e : Fin r_gen → ℤ) {z_tilde : K}
    (hz_prod : z_tilde = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ))
    (f : ℕ → Fin r_gen → ℤ) (p_err : ℕ → Fin r_gen → ℝ)
    (hfp : ∀ (j : ℕ) (ℓ : Fin r_gen),
      (f j ℓ : ℝ) = (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j ℓ)
    {j_star : ℕ} {j_sel : Fin m → ℕ}
    {ϖ : Fin m → K}
    (hϖ_eq : ∀ i : Fin m,
      ϖ i = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f (j_sel i) ℓ - f j_star ℓ))
    (hp_diff : ∀ (i : Fin m) (ℓ : Fin r_gen),
      |p_err (j_sel i) ℓ - p_err j_star ℓ| ≤ 1 / (μ : ℝ))
    (hv_approx : ∀ i : Fin m,
      |(((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤
        1 / (4 * (m : ℝ) * (q : ℝ))) :
    Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) ≤
      8 * (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) +
        (2 * (paramK m q : ℝ) / (μ : ℝ) + 2) *
          (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) := by
  let ι := PastenCol m q v_vec
  have hι_ne : Nonempty ι :=
    ⟨⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩⟩
  let n_exp : Fin r_gen → ι → ℤ :=
    fun ℓ s => e ℓ * s.1.1 + ∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) ℓ - f j_star ℓ)
  let F : Fin r_gen → ι → K :=
    fun ℓ s => ((g ℓ : 𝓞 K) : K) ^ (n_exp ℓ s)
  -- Express pastenPsi as coordinatewise product ∏ ℓ, F ℓ s
  have hψ_prod :
      pastenPsi m q v_vec z_tilde ϖ =
        (fun I : Fin r_gen → ι => ∏ ℓ : Fin r_gen, F ℓ (I ℓ)) ∘
          (fun (s : ι) (_ : Fin r_gen) => s) := by
    ext s
    dsimp only [pastenPsi, F, n_exp, Function.comp_apply]
    rw [hz_prod]
    have h1 :
        (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) ^ s.1.1 =
          ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ * s.1.1) := by
      rw [← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      rw [← zpow_mul]
    have h2 :
        (∏ i : Fin m, ϖ i ^ s.1.2 i) =
          ∏ ℓ : Fin r_gen,
            ((g ℓ : 𝓞 K) : K) ^
              (∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) ℓ - f j_star ℓ)) := by
      have hi :
          ∀ i : Fin m,
            ϖ i ^ s.1.2 i =
              ∏ ℓ : Fin r_gen,
                ((g ℓ : 𝓞 K) : K) ^ ((s.1.2 i : ℤ) * (f (j_sel i) ℓ - f j_star ℓ)) := by
        intro i
        rw [hϖ_eq i, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        rw [← zpow_natCast _ (s.1.2 i), ← zpow_mul, mul_comm (f (j_sel i) ℓ - f j_star ℓ)]
      simp_rw [hi]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      have hne0 : ((g ℓ : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)
      -- ∏ i, g_ℓ ^ (a_i) = g_ℓ ^ (∑ i, a_i)
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hne0, ih]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    exact (zpow_add₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) _ _).symm
  have hF_ne : ∀ ℓ : Fin r_gen, F ℓ ≠ 0 := by
    intro ℓ
    obtain ⟨s₀⟩ := hι_ne
    refine Function.ne_iff.mpr ⟨s₀, ?_⟩
    dsimp only [F]
    exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
  -- Apply Segre tuple height identity + diagonal composition
  have hsegre :
      Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) ≤
        ∑ ℓ : Fin r_gen, Height.logHeight (F ℓ) := by
    rw [hψ_prod]
    exact (Height.logHeight_comp_le _ _).trans_eq (Height.logHeight_fun_prod_eq hF_ne)
  -- Bound n_exp ℓ s for each ℓ : Fin r_gen and s : PastenCol m q v_vec
  have hmq_pos : (0 : ℝ) < (m : ℝ) * (q : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  let B_ceil : ℕ := Nat.ceil ((paramK m q : ℝ) / (μ : ℝ))
  have hB_ceil_le : (B_ceil : ℝ) ≤ (paramK m q : ℝ) / (μ : ℝ) + 1 := by
    dsimp only [B_ceil]
    have hnn : 0 ≤ (paramK m q : ℝ) / (μ : ℝ) := by positivity
    exact (Nat.ceil_lt_add_one hnn).le
  have hF_bound :
      ∀ ℓ : Fin r_gen,
        Height.logHeight (F ℓ) ≤
          (8 * ((e ℓ).natAbs : ℝ) + (2 * (paramK m q : ℝ) / (μ : ℝ) + 2)) *
            Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
    intro ℓ
    let B_ℓ : ℕ := 4 * (e ℓ).natAbs + B_ceil
    have hn_le : ∀ s : ι, (n_exp ℓ s).natAbs ≤ B_ℓ := by
      intro s
      suffices hreal : |((n_exp ℓ s : ℤ) : ℝ)| ≤ (B_ℓ : ℝ) by
        have h1 : (((n_exp ℓ s).natAbs : ℕ) : ℝ) ≤ (B_ℓ : ℝ) := by
          have hrw : (((n_exp ℓ s).natAbs : ℕ) : ℝ) = |((n_exp ℓ s : ℤ) : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rwa [hrw]
        exact_mod_cast h1
      -- Grid bound on x_s + (∑ v_i y_i) / (m * q) ∈ [0, 3]
      have hgrid_x :
          0 ≤ (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
            (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤
              3 := by
        have hV_w :
            ∀ p ∈ gridV m q v_vec,
              0 ≤ (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
                (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤
                  2 := by
          intro p hp
          obtain ⟨_, h0, hlt⟩ := (mem_gridV_iff hm hq hv).mp hp
          have h0_r : (0 : ℝ) ≤ (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
              ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) := by
            exact_mod_cast h0
          have hlt_r : (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
              ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) ≤ (paramK m q : ℝ) := by
            exact_mod_cast hlt.le
          have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
            dsimp only [paramK]
            push_cast
            nlinarith
          have hcombine :
              (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) =
                ((m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
                  ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) := by
            field_simp [hmq_pos.ne']
          rw [hcombine]
          exact ⟨div_nonneg h0_r hmq_pos.le,
            (div_le_iff₀ hmq_pos).mpr (by linarith)⟩
        rcases Finset.mem_union.mp s.2 with hV | himg
        · obtain ⟨h1, h2⟩ := hV_w s.1 hV
          exact ⟨h1, by linarith⟩
        · rcases Finset.mem_image.mp himg with ⟨p, hp, heq⟩
          obtain ⟨h1, h2⟩ := hV_w p hp
          rw [← heq]
          push_cast
          exact ⟨by linarith, by linarith⟩
      -- Sum of y_i ≤ paramK m q
      have hy_sum_le : (∑ i : Fin m, (s.1.2 i : ℝ)) ≤ (paramK m q : ℝ) := by
        exact_mod_cast (gridS_bounds hm hq hv s.2).1
      -- Decompose (n_exp ℓ s : ℝ) into main + arc_err + round_err
      let δ_arc : Fin m → ℝ :=
        fun i => (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))
      have hn_real :
          ((n_exp ℓ s : ℤ) : ℝ) =
            (e ℓ : ℝ) *
              ((s.1.1 : ℝ) +
                (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))) +
            (e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i) +
            (∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)) := by
        dsimp only [n_exp, δ_arc]
        push_cast
        have hdiff_i :
            ∀ i : Fin m,
              (f (j_sel i) ℓ : ℝ) - (f j_star ℓ : ℝ) =
                (e ℓ : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) +
                  (p_err (j_sel i) ℓ - p_err j_star ℓ) := by
          intro i
          rw [hfp (j_sel i) ℓ, hfp j_star ℓ]
          ring
        simp_rw [hdiff_i]
        rw [mul_add, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
          add_assoc ((e ℓ : ℝ) * (s.1.1 : ℝ)), ← Finset.sum_add_distrib,
          add_assoc ((e ℓ : ℝ) * (s.1.1 : ℝ)), ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have he_abs : |(e ℓ : ℝ)| = ((e ℓ).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have ht1 :
          |(e ℓ : ℝ) *
              ((s.1.1 : ℝ) +
                (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)))| ≤
            3 * ((e ℓ).natAbs : ℝ) := by
        rw [abs_mul, he_abs, abs_of_nonneg hgrid_x.1]
        nlinarith [hgrid_x.2]
      have harc_sum :
          |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i| ≤ 1 / 2 := by
        calc
          |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i|
            ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * δ_arc i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
              rw [← Finset.sum_mul]
          _ ≤ (paramK m q : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hy_sum_le (by positivity)
          _ ≤ 1 / 2 := by
              have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
                dsimp only [paramK]
                push_cast
                nlinarith
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              linarith
      have ht2 :
          |(e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i)| ≤
            (1 / 2) * ((e ℓ).natAbs : ℝ) := by
        rw [abs_mul, he_abs]
        nlinarith [abs_nonneg (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i)]
      have ht3 :
          |∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)| ≤
            (B_ceil : ℝ) := by
        calc
          |∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)|
            ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (μ : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hp_diff i ℓ) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) / (μ : ℝ) := by
              rw [← Finset.sum_mul, mul_one_div]
          _ ≤ (paramK m q : ℝ) / (μ : ℝ) :=
              div_le_div_of_nonneg_right hy_sum_le hμ_pos.le
          _ ≤ (B_ceil : ℝ) := Nat.le_ceil _
      rw [hn_real]
      have htri1 := abs_add_le
        ((e ℓ : ℝ) * ((s.1.1 : ℝ) +
          (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))) +
          (e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i))
        (∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) ℓ - p_err j_star ℓ))
      have htri2 := abs_add_le
        ((e ℓ : ℝ) * ((s.1.1 : ℝ) +
          (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))))
        ((e ℓ : ℝ) * (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i))
      dsimp only [B_ℓ]
      push_cast
      linarith
    have htuple := logHeight_zpow_tuple_le
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) (n_exp ℓ) hn_le
    refine htuple.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ _)
    dsimp only [B_ℓ]
    push_cast
    have h2div : 2 * ((paramK m q : ℝ) / (μ : ℝ)) = 2 * (paramK m q : ℝ) / (μ : ℝ) :=
      (mul_div_assoc _ _ _).symm
    linarith [hB_ceil_le, h2div]
  calc
    Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)
      ≤ ∑ ℓ : Fin r_gen, Height.logHeight (F ℓ) := hsegre
    _ ≤ ∑ ℓ : Fin r_gen,
          (8 * ((e ℓ).natAbs : ℝ) + (2 * (paramK m q : ℝ) / (μ : ℝ) + 2)) *
            Height.logHeight₁ ((g ℓ : 𝓞 K) : K) :=
          Finset.sum_le_sum fun ℓ _ => hF_bound ℓ
    _ = 8 * (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) +
          (2 * (paramK m q : ℝ) / (μ : ℝ) + 2) *
            (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) := by
          have hlin :
              ∀ ℓ : Fin r_gen,
                (8 * ((e ℓ).natAbs : ℝ) + (2 * (paramK m q : ℝ) / (μ : ℝ) + 2)) *
                  Height.logHeight₁ ((g ℓ : 𝓞 K) : K) =
                8 * (((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) +
                  (2 * (paramK m q : ℝ) / (μ : ℝ) + 2) *
                    Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := fun _ => by ring
          simp_rw [hlin]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ## Section 3: Explicit Field Constants, Parameter Selection, and Main Sub-Exponential `abc` Theorems -/

/-- Scale constant `C₁(K) = 4 * [K : ℚ]` governing the dyadic prime cutoff `X₀ = C₁(K) * W`. -/
noncomputable def abcScaleC1 (K : Type*) [Field K] [NumberField K] : ℝ :=
  4 * (Module.finrank ℚ K : ℝ)

/-- Net proximity constant `C_net(K)` strictly dominating all three RHS contributions of the
Number-Field Adelic Determinant Inequality (`adelic_height_determinant_bound`). -/
noncomputable def abcNetC (K : Type*) [Field K] [NumberField K] : ℝ :=
  2048 * genConstantH K * abcScaleC1 K +
    64 * abcScaleC1 K +
    128 * genConstantW K +
    128 * (Module.finrank ℚ K : ℝ)

/-- Logarithmic radical floor `L_K ≥ 64` ensuring `m = ⌊(1 / 4) * log W⌋₊ ≥ 16`,
`G_net ≤ [K : ℚ] * W`, and `2 * shellArchFactor K ≤ exp W`. -/
noncomputable def abcLogFloor (K : Type*) [Field K] [NumberField K] : ℝ :=
  64 + abcNetC K / (Module.finrank ℚ K : ℝ) +
    Real.log (8 * (fieldExponent K : ℝ)) +
    Real.log (2 * shellArchFactor K)

/-- Radical cutoff `W_K = exp (abcLogFloor K)` depending only on `K`. -/
noncomputable def abcRadFloor (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.exp (abcLogFloor K)

/-- Pigeonhole exponent coefficient `C_*(K)` dominating all denominator factors in
`exists_shell_pigeonhole` and `exists_good_prime_and_arc_points`. -/
noncomputable def abcStarC (K : Type*) [Field K] [NumberField K] : ℝ :=
  genConstantW K + abcNetC K +
    (Module.finrank ℚ K : ℝ) * (2 * shellArchFactor K + 3000 * genConstantW K) +
    655360 * genConstantH K * abcScaleC1 K +
    16 * genConstantW K + 32

/-- Quantitative sub-exponential exponent constant `C_main(K)` for `Height.logHeight₁ x`. -/
noncomputable def abcMainExpC (K : Type*) [Field K] [NumberField K] : ℝ :=
  2 * abcStarC K + 20000 * abcScaleC1 K + 20 * genConstantW K

lemma abcLogFloor_bounds (K : Type*) [Field K] [NumberField K] :
    64 ≤ abcLogFloor K ∧
    abcNetC K / (Module.finrank ℚ K : ℝ) ≤ abcLogFloor K ∧
    Real.log (8 * (fieldExponent K : ℝ)) ≤ abcLogFloor K ∧
    Real.log (2 * shellArchFactor K) ≤ abcLogFloor K := by
  have hW := one_le_genConstantW K
  have hH := one_le_genConstantH K
  have hB := shellArchFactor_ge_four K
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hM : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
  have hC1 : 4 ≤ abcScaleC1 K := by
    have hd : abcScaleC1 K = 4 * (Module.finrank ℚ K : ℝ) := rfl
    linarith
  have hCn : 0 < abcNetC K := by
    have hd : abcNetC K = 2048 * genConstantH K * abcScaleC1 K +
        64 * abcScaleC1 K + 128 * genConstantW K + 128 * (Module.finrank ℚ K : ℝ) := rfl
    nlinarith
  have h1 : 0 ≤ abcNetC K / (Module.finrank ℚ K : ℝ) := div_nonneg hCn.le (by linarith)
  have h2 : 0 ≤ Real.log (8 * (fieldExponent K : ℝ)) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (2 * shellArchFactor K) := Real.log_nonneg (by linarith)
  have hdef : abcLogFloor K =
      64 + abcNetC K / (Module.finrank ℚ K : ℝ) +
        Real.log (8 * (fieldExponent K : ℝ)) +
        Real.log (2 * shellArchFactor K) := rfl
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc
      (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
        ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          norm_num
  linarith

lemma self_le_exp (u : ℝ) : u ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

lemma self_le_exp_posLog (u : ℝ) : u ≤ Real.exp (Real.posLog u) := by
  by_cases hu : u ≤ 1
  · exact hu.trans (Real.one_le_exp Real.posLog_nonneg)
  · push Not at hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    rw [Real.posLog_eq_log_max_one hu_pos.le, max_eq_right hu.le, Real.exp_log hu_pos]

/-- For every `W ≥ 16`, `2 ≤ W * Real.log (Real.log W) / Real.log W`. -/
lemma two_le_W_mul_log_log_div_log {W : ℝ} (hW : 16 ≤ W) :
    2 ≤ W * Real.log (Real.log W) / Real.log W := by
  have hW1 : 1 ≤ W := by linarith
  have hW_pos : 0 < W := by linarith
  have hexp2_le16 : Real.exp 2 ≤ 16 := by
    have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    calc
      (Real.exp (1 / 2 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4
      _ = 16 := by norm_num
  have hlogW_ge2 : 2 ≤ Real.log W := by
    rw [Real.le_log_iff_exp_le hW_pos]
    exact hexp2_le16.trans hW
  have hlogW_pos : 0 < Real.log W := by linarith
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_half_le_two
  have hloglog_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log W) :=
    hlog2_ge_half.trans (Real.log_le_log (by norm_num) hlogW_ge2)
  have hdiv_ge4 : 4 ≤ W / Real.log W := by
    rw [le_div_iff₀ hlogW_pos]
    have h1 : Real.log W ≤ Real.sqrt W := log_le_sqrt_of_one_le hW1
    have h2 : (4 : ℝ) ≤ Real.sqrt W := by
      have h16 : Real.sqrt 16 ≤ Real.sqrt W := Real.sqrt_le_sqrt hW
      have hs16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [hs16] at h16
    calc
      4 * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul h2 h1 hlogW_pos.le (Real.sqrt_nonneg W)
      _ = W := Real.mul_self_sqrt hW_pos.le
  calc
    (2 : ℝ) = 4 * (1 / 2) := by norm_num
    _ ≤ (W / Real.log W) * Real.log (Real.log W) :=
        mul_le_mul hdiv_ge4 hloglog_ge (by norm_num) (by positivity)
    _ = W * Real.log (Real.log W) / Real.log W := by ring

/-- Elementary bound `((m : ℝ) + 2) * 2 ^ m ≤ W / log W` whenever `1 ≤ W`, `64 ≤ log W`, and
`m ≤ (1 / 4) * log W`. -/
lemma m_add_two_mul_two_pow_le_div_log {W : ℝ} (hW1 : 1 ≤ W) (hlogW : 64 ≤ Real.log W)
    {m : ℕ} (hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W) :
    ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ W / Real.log W := by
  have hW_pos : 0 < W := zero_lt_one.trans_le hW1
  have hlogW_pos : 0 < Real.log W := by linarith
  set u : ℝ := Real.exp ((1 / 4) * Real.log W)
  have hu_ge1 : 1 ≤ u := Real.one_le_exp (by linarith)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  have hu2 : u * u = Real.exp ((1 / 2) * Real.log W) := by
    dsimp only [u]
    rw [← Real.exp_add]
    congr 1
    ring
  have hu4 : (u * u) * (u * u) = W := by
    rw [hu2, ← Real.exp_add]
    have hrw : (1 / 2) * Real.log W + (1 / 2) * Real.log W = Real.log W := by ring
    rw [hrw, Real.exp_log hW_pos]
  have hpow2 : (2 : ℝ) ^ m ≤ u := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero)
      linarith
    calc
      (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_le_e m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ u := Real.exp_le_exp.mpr hm_le
  have hm2_le : (m : ℝ) + 2 ≤ u := by
    have h1 : (m : ℝ) + 2 ≤ (1 / 2) * Real.log W := by linarith
    have h2 : (1 / 2) * Real.log W ≤ u := by
      have hlog_u2 : Real.log (u * u) = (1 / 2) * Real.log W := by
        rw [hu2, Real.log_exp]
      have hle_sq := log_le_sqrt_of_one_le (by nlinarith : 1 ≤ u * u)
      rw [hlog_u2, Real.sqrt_mul_self hu_pos.le] at hle_sq
      exact hle_sq
    exact h1.trans h2
  have hprod_le : ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ u * u :=
    mul_le_mul hm2_le hpow2 (by positivity) hu_pos.le
  have hlog_le_u2 : Real.log W ≤ u * u := by
    have h := log_le_sqrt_of_one_le hW1
    have hsq : Real.sqrt W = u * u := by
      rw [← hu4, Real.sqrt_mul_self (mul_nonneg hu_pos.le hu_pos.le)]
    rwa [hsq] at h
  rw [le_div_iff₀ hlogW_pos]
  calc
    (((m : ℝ) + 2) * (2 : ℝ) ^ m) * Real.log W
      ≤ (u * u) * (u * u) :=
        mul_le_mul hprod_le hlog_le_u2 hlogW_pos.le (mul_nonneg hu_pos.le hu_pos.le)
    _ = W := hu4

private lemma large_W_scale_bounds {K : Type*} [Field K] [NumberField K]
    {W : ℝ} (hWK_le : abcRadFloor K ≤ W) :
    0 < W ∧
    16 ≤ W ∧
    1 ≤ W ∧
    abcLogFloor K ≤ Real.log W ∧
    64 ≤ Real.log W ∧
    1 ≤ Real.log (Real.log W) ∧
    W / Real.log W ≤ W * Real.log (Real.log W) / Real.log W ∧
    Real.log W ≤ W * Real.log (Real.log W) / Real.log W ∧
    64 ≤ W * Real.log (Real.log W) / Real.log W ∧
    W ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := by
  have hLK_ge64 : 64 ≤ abcLogFloor K := (abcLogFloor_bounds K).1
  have hW_pos : 0 < W := (Real.exp_pos (abcLogFloor K)).trans_le hWK_le
  have hlogW_ge_LK : abcLogFloor K ≤ Real.log W := by
    have h := Real.log_le_log (Real.exp_pos (abcLogFloor K)) hWK_le
    rwa [Real.log_exp] at h
  have hlogW_ge64 : 64 ≤ Real.log W := hLK_ge64.trans hlogW_ge_LK
  have hW_ge16 : 16 ≤ W := by
    have h16_le_exp64 : (16 : ℝ) ≤ Real.exp 64 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero); linarith
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp 64 := Real.exp_le_exp.mpr (by norm_num)
    exact (h16_le_exp64.trans (Real.exp_le_exp.mpr hLK_ge64)).trans hWK_le
  have hW1 : 1 ≤ W := by linarith only [hW_ge16]
  have hloglogW_ge1 : 1 ≤ Real.log (Real.log W) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hlogW_ge64])]
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h2 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]
      nlinarith only [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]
    linarith only [hlogW_ge64, hexp1_le4]
  have hlogW_le_div : Real.log W ≤ W / Real.log W := by
    rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
    have h1 := log_le_sqrt_of_one_le hW1
    calc
      Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_self_le_mul_self (by linarith only [hlogW_ge64]) h1
      _ = W := Real.mul_self_sqrt hW_pos.le
  have hdiv_le_Ψ : W / Real.log W ≤ W * Real.log (Real.log W) / Real.log W := by
    rw [mul_comm W, mul_div_assoc]
    calc
      W / Real.log W = 1 * (W / Real.log W) := (one_mul _).symm
      _ ≤ Real.log (Real.log W) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_right hloglogW_ge1
            (div_nonneg hW_pos.le (by linarith only [hlogW_ge64]))
  have hlogW_le_Ψ : Real.log W ≤ W * Real.log (Real.log W) / Real.log W :=
    hlogW_le_div.trans hdiv_le_Ψ
  have hΨ_ge64 : 64 ≤ W * Real.log (Real.log W) / Real.log W := hlogW_ge64.trans hlogW_le_Ψ
  have hW_le_expΨ : W ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) :=
    calc
      W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := Real.exp_le_exp.mpr hlogW_le_Ψ
  exact ⟨hW_pos, hW_ge16, hW1, hlogW_ge_LK, hlogW_ge64, hloglogW_ge1,
    hdiv_le_Ψ, hlogW_le_Ψ, hΨ_ge64, hW_le_expΨ⟩

private lemma large_height_dyadic_bounds {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    {W : ℝ} (hWK_le : abcRadFloor K ≤ W)
    (h_gt : Real.exp (abcMainExpC K * (W * Real.log (Real.log W) / Real.log W)) <
      Height.logHeight₁ x) :
    20 * genConstantW K * W ≤ Height.logHeight₁ x ∧
    Height.logHeight₁ x / 2 ≤ Height.logHeight₁ (abcInvolution x) ∧
    Height.logHeight₁ (abcInvolution x) ≤ 2 * Height.logHeight₁ x ∧
    (abcInvolution x) ^ fieldExponent K ≠ 0 ∧
    (abcInvolution x) ^ fieldExponent K ≠ 1 ∧
    16384 ≤ Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) ∧
    (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) ≤
      Height.logHeight₁ x / (abcScaleC1 K * W) ∧
    abcScaleC1 K * W ≤
      Height.logHeight₁ x / (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) ∧
    Height.logHeight₁ x / (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) ≤
      2 * (abcScaleC1 K * W) ∧
    Real.exp (abcStarC K * (W * Real.log (Real.log W) / Real.log W)) ≤
      Real.sqrt (Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W)) : ℝ) := by
  obtain ⟨hW_pos, hW_ge16, _, _, _, _, _, hlogW_le_Ψ, hΨ_ge64, _⟩ :=
    large_W_scale_bounds hWK_le
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let M_K : ℕ := fieldExponent K
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let B_0 : ℝ := shellArchFactor K
  let C_1 : ℝ := abcScaleC1 K
  let C_net : ℝ := abcNetC K
  let C_star : ℝ := abcStarC K
  let Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  let H_x : ℝ := Height.logHeight₁ x
  let y : K := abcInvolution x
  let H_y : ℝ := Height.logHeight₁ y
  let z_tilde : K := y ^ M_K
  let X_0 : ℝ := C_1 * W
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hM_rge1 : (1 : ℝ) ≤ (M_K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hB0_ge4 : 4 ≤ B_0 := shellArchFactor_ge_four K
  have hC1_ge4 : 4 ≤ C_1 := by
    have hd : C_1 = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_pos : 0 < C_net := by
    have hd : C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hCstar_pos : 0 < C_star := by
    have hd : C_star = C_W + C_net + n_K * (2 * B_0 + 3000 * C_W) +
        655360 * C_H * C_1 + 16 * C_W + 32 := rfl
    nlinarith only [hd, hCW_ge1, hCnet_pos, hn_ge1, hB0_ge4, hCH_ge1, hC1_ge4]
  have hΨ_pos : 0 < Ψ_W := by change 0 < W * Real.log (Real.log W) / Real.log W; linarith only [hΨ_ge64]
  have hX0_pos : 0 < X_0 := mul_pos (by linarith only [hC1_ge4]) hW_pos
  have hHx_gt_split :
      Real.exp (2 * C_star * Ψ_W) *
        Real.exp (20000 * C_1 * Ψ_W) *
        Real.exp (20 * C_W * Ψ_W) < H_x := by
    rw [← Real.exp_add, ← Real.exp_add]
    have heq :
        2 * C_star * Ψ_W + 20000 * C_1 * Ψ_W + 20 * C_W * Ψ_W =
          abcMainExpC K * Ψ_W := by
      have hd : abcMainExpC K = 2 * C_star + 20000 * C_1 + 20 * C_W := rfl
      rw [hd]; ring
    rwa [heq]
  have hexp_20000 : 20000 * X_0 ≤ Real.exp (20000 * C_1 * Ψ_W) := by
    have h1 : 20000 * C_1 + Real.log W ≤ 20000 * C_1 * Ψ_W := by
      change 20000 * C_1 + Real.log W ≤ 20000 * C_1 * (W * Real.log (Real.log W) / Real.log W)
      nlinarith only [hC1_ge4, hΨ_ge64, hlogW_le_Ψ]
    calc
      20000 * X_0 = (20000 * C_1) * Real.exp (Real.log W) := by
        dsimp only [X_0]; rw [Real.exp_log hW_pos]; ring
      _ ≤ Real.exp (20000 * C_1) * Real.exp (Real.log W) :=
        mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (20000 * C_1 + Real.log W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (20000 * C_1 * Ψ_W) := Real.exp_le_exp.mpr h1
  have hexp_20CW : 20 * C_W * W ≤ Real.exp (20 * C_W * Ψ_W) := by
    have h1 : 20 * C_W + Real.log W ≤ 20 * C_W * Ψ_W := by
      change 20 * C_W + Real.log W ≤ 20 * C_W * (W * Real.log (Real.log W) / Real.log W)
      nlinarith only [hCW_ge1, hΨ_ge64, hlogW_le_Ψ]
    calc
      20 * C_W * W = (20 * C_W) * Real.exp (Real.log W) := by
        rw [Real.exp_log hW_pos]
      _ ≤ Real.exp (20 * C_W) * Real.exp (Real.log W) :=
        mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (20 * C_W + Real.log W) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (20 * C_W * Ψ_W) := Real.exp_le_exp.mpr h1
  have hHx_ge_20000X0 : 20000 * X_0 ≤ H_x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * C_star * Ψ_W) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (20 * C_W * Ψ_W) := Real.one_le_exp (by positivity)
    calc
      20000 * X_0 = 1 * (20000 * X_0) * 1 := by ring
      _ ≤ Real.exp (2 * C_star * Ψ_W) * Real.exp (20000 * C_1 * Ψ_W) *
            Real.exp (20 * C_W * Ψ_W) :=
          mul_le_mul
            (mul_le_mul h1 hexp_20000 (by positivity) (Real.exp_pos _).le)
            h2 zero_le_one (by positivity)
      _ ≤ H_x := hHx_gt_split.le
  have hHx_ge_20CWW : 20 * C_W * W ≤ H_x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * C_star * Ψ_W) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (20000 * C_1 * Ψ_W) := Real.one_le_exp (by positivity)
    calc
      20 * C_W * W = 1 * 1 * (20 * C_W * W) := by ring
      _ ≤ Real.exp (2 * C_star * Ψ_W) * Real.exp (20000 * C_1 * Ψ_W) *
            Real.exp (20 * C_W * Ψ_W) :=
          mul_le_mul (mul_le_mul h1 h2 zero_le_one (Real.exp_pos _).le)
            hexp_20CW (by positivity) (by positivity)
      _ ≤ H_x := hHx_gt_split.le
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hHx_ge_2nlog2 : 2 * (n_K * Real.log 2) < H_x := by
    have hd1 : C_1 = 4 * n_K := rfl
    have hd2 : X_0 = C_1 * W := rfl
    have hX0_ge : 4 * n_K * 16 ≤ X_0 := by nlinarith only [hd1, hd2, hn_ge1, hW_ge16]
    nlinarith only [hn_ge1, hlog2_le1, hX0_ge, hHx_ge_20000X0]
  have hHy_ge_half : H_x / 2 ≤ H_y := by
    have h : H_x ≤ H_y + n_K * Real.log 2 := logHeight₁_le_abcInvolution_add hx0 hx1
    linarith only [h, hHx_ge_2nlog2]
  have hHy_le_two : H_y ≤ 2 * H_x := by
    have h : H_y ≤ H_x + n_K * Real.log 2 := logHeight₁_abcInvolution_le hx0
    have hnl_nn : 0 ≤ n_K * Real.log 2 :=
      mul_nonneg (by linarith only [hn_ge1]) (Real.log_nonneg (by norm_num))
    linarith only [h, hHx_ge_2nlog2, hnl_nn]
  have hz0 : z_tilde ≠ 0 := pow_ne_zero M_K (abcInvolution_ne_zero hx0 hx1)
  have hz1 : z_tilde ≠ 1 := by
    intro h1
    have hpow := Height.logHeight₁_pow y M_K
    rw [show y ^ M_K = z_tilde from rfl, h1, Height.logHeight₁_one] at hpow
    have hHy0 : H_y = 0 := by
      have : (M_K : ℝ) * H_y = 0 := hpow.symm
      rcases mul_eq_zero.mp this with hm0 | hy0
      · exfalso; linarith only [hm0, hM_rge1]
      · exact hy0
    linarith only [hHy0, hHy_ge_half, hX0_pos, hHx_ge_20000X0]
  let d : ℕ := Nat.floor (H_x / X_0)
  have hratio_ge20000 : (20000 : ℝ) ≤ H_x / X_0 := (le_div_iff₀ hX0_pos).mpr hHx_ge_20000X0
  have hd_ge20000 : 20000 ≤ d := Nat.le_floor hratio_ge20000
  have hd_ge16384 : 16384 ≤ d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hd_le_ratio : (d : ℝ) ≤ H_x / X_0 := Nat.floor_le (by positivity)
  have hratio_le_2d : (H_x / X_0) / 2 ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (H_x / X_0)
    change H_x / X_0 < (d : ℝ) + 1 at hlt
    linarith only [hlt, hratio_ge20000]
  have hHxd_lo : X_0 ≤ H_x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact (le_div_iff₀ hX0_pos).mp hd_le_ratio
  have hHxd_hi : H_x / (d : ℝ) ≤ 2 * X_0 := by
    rw [div_le_iff₀ hd_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hratio_le_2d
    have h2 := (div_le_iff₀ hX0_pos).mp h1
    linarith only [h2]
  have hsqrt_d_ge : Real.exp (C_star * Ψ_W) ≤ Real.sqrt (d : ℝ) := by
    have hd_ge_exp2 : Real.exp (2 * C_star * Ψ_W) ≤ (d : ℝ) := by
      have h2X0 : 2 * X_0 ≤ Real.exp (20000 * C_1 * Ψ_W) := by linarith only [hexp_20000, hX0_pos]
      have h1 : (1 : ℝ) ≤ Real.exp (20 * C_W * Ψ_W) := Real.one_le_exp (by positivity)
      have hprod :
          Real.exp (2 * C_star * Ψ_W) * (2 * X_0) ≤ H_x := by
        have hm1 :
            Real.exp (2 * C_star * Ψ_W) * (2 * X_0) ≤
              Real.exp (2 * C_star * Ψ_W) * Real.exp (20000 * C_1 * Ψ_W) :=
          mul_le_mul_of_nonneg_left h2X0 (Real.exp_pos _).le
        have hm2 :
            Real.exp (2 * C_star * Ψ_W) * Real.exp (20000 * C_1 * Ψ_W) ≤
              Real.exp (2 * C_star * Ψ_W) * Real.exp (20000 * C_1 * Ψ_W) *
                Real.exp (20 * C_W * Ψ_W) :=
          le_mul_of_one_le_right (by positivity) h1
        exact (hm1.trans hm2).trans hHx_gt_split.le
      have hdiv : Real.exp (2 * C_star * Ψ_W) ≤ (H_x / X_0) / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        rwa [mul_comm X_0 2]
      exact hdiv.trans hratio_le_2d
    have hsq : Real.exp (2 * C_star * Ψ_W) =
        Real.exp (C_star * Ψ_W) * Real.exp (C_star * Ψ_W) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← Real.sqrt_mul_self (Real.exp_pos (C_star * Ψ_W)).le, ← hsq]
    exact Real.sqrt_le_sqrt hd_ge_exp2
  exact ⟨hHx_ge_20CWW, hHy_ge_half, hHy_le_two, hz0, hz1,
    hd_ge16384, hd_le_ratio, hHxd_lo, hHxd_hi, hsqrt_d_ge⟩

private noncomputable def shellBoxRadius (K : Type*) [Field K] [NumberField K]
    (W G_tot : ℝ) : ℕ :=
  Nat.floor (Real.exp ((G_tot - abcNetC K * W / Real.log W) / (Module.finrank ℚ K : ℝ)) /
    shellArchFactor K)

private lemma shell_box_budget_bounds {K : Type*} [Field K] [NumberField K]
    {W G_tot : ℝ} (hWK_le : abcRadFloor K ≤ W)
    (hG_lo_X0 :
      abcScaleC1 K * W - (Module.finrank ℚ K : ℝ) * W -
        (Module.finrank ℚ K : ℝ) * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot) :
    1 ≤ shellBoxRadius K W G_tot ∧
    1 ≤ shellArchFactor K * (shellBoxRadius K W G_tot : ℝ) ∧
    abcNetC K * W / Real.log W ≤
      G_tot - (Module.finrank ℚ K : ℝ) *
        Real.log (shellArchFactor K * (shellBoxRadius K W G_tot : ℝ)) ∧
    (Module.finrank ℚ K : ℝ) *
      Real.log (2 * (shellArchFactor K * (shellBoxRadius K W G_tot : ℝ))) < G_tot ∧
    Real.exp (G_tot - abcNetC K * W / Real.log W) ≤
      (2 * shellArchFactor K) ^ (Module.finrank ℚ K) *
        (shellBoxRadius K W G_tot : ℝ) ^ (Module.finrank ℚ K) := by
  obtain ⟨hW_pos, hW_ge16, hW1, hlogW_ge_LK, hlogW_ge64, _, _, _, _, _⟩ :=
    large_W_scale_bounds hWK_le
  let n : ℕ := Module.finrank ℚ K
  let n_K : ℝ := (n : ℝ)
  let B_0 : ℝ := shellArchFactor K
  let C_net : ℝ := abcNetC K
  let G_net : ℝ := C_net * W / Real.log W
  let R_real : ℝ := Real.exp ((G_tot - G_net) / n_K) / B_0
  let R_box : ℕ := shellBoxRadius K W G_tot
  let B_arch : ℝ := B_0 * (R_box : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hn_rpos : 0 < n_K := by linarith only [hn_ge1]
  have hB0_ge4 : 4 ≤ B_0 := shellArchFactor_ge_four K
  have hB0_pos : 0 < B_0 := by linarith only [hB0_ge4]
  have hCW_ge1 : 1 ≤ genConstantW K := one_le_genConstantW K
  have hCH_ge1 : 1 ≤ genConstantH K := one_le_genConstantH K
  have hC1_ge4 : 4 ≤ abcScaleC1 K := by
    have hd : abcScaleC1 K = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_ge : 128 * n_K ≤ C_net := by
    have hd : C_net = 2048 * genConstantH K * abcScaleC1 K +
        64 * abcScaleC1 K + 128 * genConstantW K + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge, hn_rpos]
  have hlogW_le_W : Real.log W ≤ W := by
    have hsq := log_le_sqrt_of_one_le hW1
    have hsr : Real.sqrt W ≤ W := by
      have hm : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul_of_nonneg_right
          (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
          (Real.sqrt_nonneg W)
      rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm
    exact hsq.trans hsr
  have hlog8M_le_W : Real.log (8 * (fieldExponent K : ℝ)) ≤ W :=
    ((abcLogFloor_bounds K).2.2.1.trans hlogW_ge_LK).trans hlogW_le_W
  have hG_ge_2nW : 2 * n_K * W ≤ G_tot := by
    have hd1 : abcScaleC1 K = 4 * n_K := rfl
    have h1 : n_K * Real.log (8 * (fieldExponent K : ℝ)) ≤ n_K * W :=
      mul_le_mul_of_nonneg_left hlog8M_le_W hn_rpos.le
    have hG_lo' : 4 * n_K * W - n_K * W - n_K * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot := by
      rwa [← hd1]
    linarith only [hG_lo', h1]
  have hGnet_le_nW : G_net ≤ n_K * W := by
    have h1 : C_net / n_K ≤ Real.log W := (abcLogFloor_bounds K).2.1.trans hlogW_ge_LK
    dsimp only [G_net]
    rw [div_le_iff₀ (by linarith only [hlogW_ge64])]
    have hm := (div_le_iff₀ hn_rpos).mp h1
    have hm2 := mul_le_mul_of_nonneg_right hm hW_pos.le
    linarith only [hm2]
  have hGnet_gt_nlog2 : n_K * Real.log 2 < G_net := by
    have h4 : (4 : ℝ) ≤ W / Real.log W := by
      have hrw := log_le_sqrt_of_one_le hW1
      have hs4 : (4 : ℝ) ≤ Real.sqrt W := by
        have h16 := Real.sqrt_le_sqrt hW_ge16
        have hs16 : Real.sqrt (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rwa [hs16] at h16
      rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
      calc
        4 * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
          mul_le_mul hs4 hrw (by linarith only [hlogW_ge64]) (Real.sqrt_nonneg W)
        _ = W := Real.mul_self_sqrt hW_pos.le
    have hgn : 128 * n_K * 4 ≤ G_net := by
      dsimp only [G_net]
      rw [mul_div_assoc]
      exact mul_le_mul hCnet_ge h4 (by norm_num) hCnet_pos.le
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hnl : n_K * Real.log 2 ≤ n_K := by
      simpa using mul_le_mul_of_nonneg_left hlog2_le1 hn_rpos.le
    linarith only [hgn, hnl, hn_rpos]
  have hR_real_ge2 : 2 ≤ R_real := by
    dsimp only [R_real]
    rw [le_div_iff₀ hB0_pos]
    have hlog2B0 : Real.log (2 * B_0) ≤ (G_tot - G_net) / n_K := by
      have h1 : Real.log (2 * B_0) ≤ abcLogFloor K := (abcLogFloor_bounds K).2.2.2
      have h2 : abcLogFloor K ≤ W := hlogW_ge_LK.trans hlogW_le_W
      have h3 : W ≤ (G_tot - G_net) / n_K := by
        rw [le_div_iff₀ hn_rpos]
        linarith only [hG_ge_2nW, hGnet_le_nW]
      exact (h1.trans h2).trans h3
    have hexp := Real.exp_le_exp.mpr hlog2B0
    rwa [Real.exp_log (mul_pos (by norm_num) hB0_pos)] at hexp
  have hR_ge2 : 2 ≤ R_box := Nat.le_floor hR_real_ge2
  have hR_ge1 : 1 ≤ R_box := by omega
  have hR_le : (R_box : ℝ) ≤ R_real :=
    Nat.floor_le (div_nonneg (Real.exp_pos _).le hB0_pos.le)
  have hR_ge_half : R_real / 2 ≤ (R_box : ℝ) := by
    have hlt : R_real < (R_box : ℝ) + 1 := Nat.lt_floor_add_one R_real
    linarith only [hlt, hR_real_ge2]
  have hB_ge4 : 4 ≤ B_arch := by
    have hR1 : (1 : ℝ) ≤ (R_box : ℝ) := Nat.one_le_cast.mpr hR_ge1
    dsimp only [B_arch]
    calc
      (4 : ℝ) = 4 * 1 := by norm_num
      _ ≤ B_0 * (R_box : ℝ) := mul_le_mul hB0_ge4 hR1 zero_le_one hB0_pos.le
  have hB_ge1 : 1 ≤ B_arch := by linarith only [hB_ge4]
  have hB_le_exp : B_arch ≤ Real.exp ((G_tot - G_net) / n_K) := by
    dsimp only [B_arch]
    have hm := mul_le_mul_of_nonneg_left hR_le hB0_pos.le
    have hrw : B_0 * R_real = Real.exp ((G_tot - G_net) / n_K) := by
      dsimp only [R_real]
      exact mul_div_cancel₀ _ hB0_pos.ne'
    rwa [hrw] at hm
  have hGnet_le_diff : G_net ≤ G_tot - n_K * Real.log B_arch := by
    have hlog := Real.log_le_log (by linarith only [hB_ge1]) hB_le_exp
    rw [Real.log_exp] at hlog
    have hm := (le_div_iff₀ hn_rpos).mp hlog
    linarith only [hm]
  have hG_gt_shell : n_K * Real.log (2 * B_arch) < G_tot := by
    rw [Real.log_mul (by norm_num) (by linarith only [hB_ge1]), mul_add]
    linarith only [hGnet_gt_nlog2, hGnet_le_diff]
  have hR_pow : Real.exp (G_tot - G_net) ≤ (2 * B_0) ^ n * (R_box : ℝ) ^ n := by
    have h1 : Real.exp ((G_tot - G_net) / n_K) ≤ (2 * B_0) * (R_box : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hR_ge_half (by linarith only [hB0_pos] : 0 ≤ 2 * B_0)
      have hrw : (2 * B_0) * (R_real / 2) = Real.exp ((G_tot - G_net) / n_K) := by
        dsimp only [R_real]
        field_simp [hB0_pos.ne']
      rwa [hrw] at hm
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    rw [← Real.exp_nat_mul, mul_pow] at hpow
    have hmul_n : (n : ℝ) * ((G_tot - G_net) / n_K) = G_tot - G_net :=
      mul_div_cancel₀ _ hn_rpos.ne'
    rwa [hmul_n] at hpow
  exact ⟨hR_ge1, hB_ge1, hGnet_le_diff, hG_gt_shell, hR_pow⟩

private lemma pigeonhole_card_ge_arc_threshold {K : Type*} [Field K] [NumberField K]
    {W H_x H_y G_tot : ℝ} {r_gen A d R_box N_card : ℕ}
    (hWK_le : abcRadFloor K ≤ W)
    (hHy_ge_half : H_x / 2 ≤ H_y)
    (hHy_le_two : H_y ≤ 2 * H_x)
    (hr_gen_bound : (r_gen : ℝ) ≤ genConstantW K * W / Real.log W)
    (hA_lower : (fieldExponent K : ℝ) * H_y ≤ (A : ℝ) * (genConstantW K * W))
    (hA_upper : (A : ℝ) ≤ genConstantH K * H_y)
    (hA_ge10 : 10 ≤ A)
    (hd_ge1 : 1 ≤ d)
    (hd_le_ratio : (d : ℝ) ≤ H_x / (abcScaleC1 K * W))
    (hHxd_hi : H_x / (d : ℝ) ≤ 2 * (abcScaleC1 K * W))
    (hsqrt_d_ge :
      Real.exp (abcStarC K * (W * Real.log (Real.log W) / Real.log W)) ≤ Real.sqrt (d : ℝ))
    (hR_pow :
      Real.exp (G_tot - abcNetC K * W / Real.log W) ≤
        (2 * shellArchFactor K) ^ (Module.finrank ℚ K) *
          (R_box : ℝ) ^ (Module.finrank ℚ K))
    (hJset_card_raw :
      ((A / 4 : ℕ) : ℝ) * (R_box : ℝ) ^ (Module.finrank ℚ K) ≤
        (N_card : ℝ) *
          ((Nat.floor ((1 / 4) * Real.log W) : ℝ) ^ r_gen *
            (544 * ((1 + genConstantW K * W) + 2)) ^ (Module.finrank ℚ K) *
            Real.exp G_tot)) :
    131072 * (Nat.floor ((1 / 4) * Real.log W) : ℝ) ^ 6 *
      (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤ (N_card : ℝ) := by
  obtain ⟨hW_pos, _, hW1, _, hlogW_ge64, hloglogW_ge1, hdiv_le_Ψ, _, hΨ_ge64, hW_le_expΨ⟩ :=
    large_W_scale_bounds hWK_le
  let n : ℕ := Module.finrank ℚ K
  let n_K : ℝ := (n : ℝ)
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let B_0 : ℝ := shellArchFactor K
  let C_1 : ℝ := abcScaleC1 K
  let C_net : ℝ := abcNetC K
  let C_star : ℝ := abcStarC K
  let Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  let G_net : ℝ := C_net * W / Real.log W
  let L_bound : ℝ := 1 + C_W * W
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  let J : ℕ := A / 4
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hn_rpos : 0 < n_K := by linarith only [hn_ge1]
  have hM_rge1 : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCW_pos : 0 < C_W := by linarith only [hCW_ge1]
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hCH_pos : 0 < C_H := by linarith only [hCH_ge1]
  have hB0_pos : 0 < B_0 := by have := shellArchFactor_ge_four K; linarith only [this]
  have hC1_ge4 : 4 ≤ C_1 := by
    have hd : C_1 = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_pos : 0 < C_net := by
    have hd : C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hΨ_ge1 : 1 ≤ Ψ_W := by change 1 ≤ W * Real.log (Real.log W) / Real.log W; linarith only [hΨ_ge64]
  have hΨ_pos : 0 < Ψ_W := by linarith only [hΨ_ge1]
  have hX0_pos : 0 < C_1 * W := mul_pos (by linarith only [hC1_ge4]) hW_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
  have hL_pos : 0 < L_bound := by dsimp only [L_bound]; positivity
  have hJ_ge_A8 : (A : ℝ) / 8 ≤ (J : ℝ) := by
    have hnat : A ≤ 8 * J := by omega
    have hcast : (A : ℝ) ≤ 8 * (J : ℝ) := by exact_mod_cast hnat
    linarith only [hcast]
  have hJset_after_cancel :
      (J : ℝ) ≤
        (N_card : ℝ) *
          ((2 * B_0) ^ n * (m : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) *
            Real.exp G_net) := by
    have hm1 := mul_le_mul_of_nonneg_left hR_pow (Nat.cast_nonneg J)
    have hm2 :
        (J : ℝ) * (((2 * B_0) ^ n) * ((R_box : ℝ) ^ n)) =
          ((2 * B_0) ^ n) * ((J : ℝ) * ((R_box : ℝ) ^ n)) := by ring
    have hm3 := mul_le_mul_of_nonneg_left hJset_card_raw
      (pow_nonneg (by linarith only [hB0_pos] : 0 ≤ 2 * B_0) n)
    have hexp_split : Real.exp G_tot = Real.exp G_net * Real.exp (G_tot - G_net) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcomb :
        (J : ℝ) * Real.exp (G_tot - G_net) ≤
          ((N_card : ℝ) *
            ((2 * B_0) ^ n * (m : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) *
              Real.exp G_net)) *
            Real.exp (G_tot - G_net) := by
      calc
        (J : ℝ) * Real.exp (G_tot - G_net)
          ≤ (J : ℝ) * (((2 * B_0) ^ n) * ((R_box : ℝ) ^ n)) := hm1
        _ = ((2 * B_0) ^ n) * ((J : ℝ) * ((R_box : ℝ) ^ n)) := hm2
        _ ≤ ((2 * B_0) ^ n) *
              ((N_card : ℝ) *
                ((m : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_tot)) := hm3
        _ = ((N_card : ℝ) *
              ((2 * B_0) ^ n * (m : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) *
                Real.exp G_net)) *
              Real.exp (G_tot - G_net) := by
              rw [hexp_split]; ring
    exact le_of_mul_le_mul_right hcomb (Real.exp_pos _)
  have hJ_ge_d : (d : ℝ) / (16 * C_W) ≤ (J : ℝ) := by
    have hA_ge_d : (d : ℝ) / (2 * C_W) ≤ (A : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (d : ℝ) * (C_1 * W) ≤ H_x := (le_div_iff₀ hX0_pos).mp hd_le_ratio
      have hHx_nn : 0 ≤ H_x := (mul_nonneg hd_pos.le hX0_pos.le).trans h1
      have h2 : H_x / 2 ≤ (fieldExponent K : ℝ) * H_y := by
        calc
          H_x / 2 = 1 * (H_x / 2) := (one_mul _).symm
          _ ≤ (fieldExponent K : ℝ) * H_y :=
              mul_le_mul hM_rge1 hHy_ge_half (div_nonneg hHx_nn (by norm_num)) (by positivity)
      have h3 : H_x / 2 ≤ (A : ℝ) * (C_W * W) := h2.trans hA_lower
      have h4 : (d : ℝ) * (4 * W) ≤ H_x := by
        have : 4 * W ≤ C_1 * W := mul_le_mul_of_nonneg_right hC1_ge4 hW_pos.le
        exact (mul_le_mul_of_nonneg_left this hd_pos.le).trans h1
      have h5 : ((d : ℝ) * 2) * W ≤ ((A : ℝ) * (2 * C_W)) * W := by
        have ha : ((d : ℝ) * 2) * W = ((d : ℝ) * (4 * W)) / 2 := by ring
        have hb : (A : ℝ) * (C_W * W) ≤ ((A : ℝ) * (2 * C_W)) * W := by
          have : 0 ≤ (A : ℝ) * (C_W * W) :=
            mul_nonneg (Nat.cast_nonneg A) (mul_nonneg hCW_pos.le hW_pos.le)
          linarith only [this, show ((A : ℝ) * (2 * C_W)) * W = 2 * ((A : ℝ) * (C_W * W)) by ring]
        calc
          ((d : ℝ) * 2) * W = ((d : ℝ) * (4 * W)) / 2 := ha
          _ ≤ H_x / 2 := div_le_div_of_nonneg_right h4 (by norm_num)
          _ ≤ (A : ℝ) * (C_W * W) := h3
          _ ≤ ((A : ℝ) * (2 * C_W)) * W := hb
      exact le_of_mul_le_mul_right h5 hW_pos |> fun h => by linarith only [h]
    calc
      (d : ℝ) / (16 * C_W) = ((d : ℝ) / (2 * C_W)) / 8 := by ring
      _ ≤ (A : ℝ) / 8 := div_le_div_of_nonneg_right hA_ge_d (by norm_num)
      _ ≤ (J : ℝ) := hJ_ge_A8
  have hAd_le : 1 + (A : ℝ) / (d : ℝ) ≤ 5 * C_H * C_1 * W := by
    have h1 : (A : ℝ) ≤ 2 * C_H * H_x := by
      calc
        (A : ℝ) ≤ C_H * H_y := hA_upper
        _ ≤ C_H * (2 * H_x) := mul_le_mul_of_nonneg_left hHy_le_two hCH_pos.le
        _ = 2 * C_H * H_x := by ring
    have h2 : H_x ≤ 2 * (C_1 * W) * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
    have h3 : (A : ℝ) / (d : ℝ) ≤ 4 * C_H * C_1 * W := by
      rw [div_le_iff₀ hd_pos]
      calc
        (A : ℝ) ≤ 2 * C_H * H_x := h1
        _ ≤ 2 * C_H * (2 * (C_1 * W) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hCH_pos.le)
        _ = 4 * C_H * C_1 * W * (d : ℝ) := by ring
    have h4 : (1 : ℝ) ≤ C_H * C_1 * W := by
      have hCC : 1 ≤ C_H * C_1 :=
        one_le_mul_of_one_le_of_one_le hCH_ge1 (by linarith only [hC1_ge4])
      exact one_le_mul_of_one_le_of_one_le hCC hW1
    linarith only [h3, h4]
  have hm_le_W : (m : ℝ) ≤ W := by
    have hlog_le_W : Real.log W ≤ W := by
      have hsq := log_le_sqrt_of_one_le hW1
      have hsr : Real.sqrt W ≤ W := by
        have hm0 : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
          mul_le_mul_of_nonneg_right
            (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
            (Real.sqrt_nonneg W)
        rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm0
      exact hsq.trans hsr
    linarith only [hm_le, hlog_le_W]
  have hLHS_le :
      131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤
        (655360 * C_H * C_1 * W ^ 7) * Real.sqrt (d : ℝ) := by
    have hm6 : (m : ℝ) ^ 6 ≤ W ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_W 6
    have hlogd : Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) :=
      log_le_sqrt_of_one_le (Nat.one_le_cast.mpr hd_ge1)
    have h1 : 131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) ≤
        655360 * C_H * C_1 * W ^ 7 := by
      have hm_mul := mul_le_mul hm6 hAd_le (by positivity) (pow_nonneg hW_pos.le 6)
      linarith only [hm_mul]
    exact mul_le_mul h1 hlogd (Real.log_nonneg (Nat.one_le_cast.mpr hd_ge1)) (by positivity)
  let Denom : ℝ :=
    (2 * B_0) ^ n * (m : ℝ) ^ r_gen * ((544 * (L_bound + 2)) ^ n) * Real.exp G_net
  have hDenom_pos : 0 < Denom := by
    dsimp only [Denom]
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
    positivity
  have hprod_exp :
      (16 * C_W) * (655360 * C_H * C_1 * W ^ 7) * Denom ≤ Real.exp (C_star * Ψ_W) := by
    have hf1 : 16 * C_W ≤ Real.exp ((16 * C_W) * Ψ_W) :=
      (self_le_exp (16 * C_W)).trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_right (by linarith only [hCW_ge1]) hΨ_ge1))
    have hf2 :
        655360 * C_H * C_1 * W ^ 7 ≤ Real.exp ((655360 * C_H * C_1 + 7) * Ψ_W) := by
      have hw7 : W ^ 7 ≤ Real.exp (7 * Ψ_W) := by
        calc
          W ^ 7 ≤ (Real.exp Ψ_W) ^ 7 := pow_le_pow_left₀ hW_pos.le hW_le_expΨ 7
          _ = Real.exp (7 * Ψ_W) := by rw [← Real.exp_nat_mul]; norm_num
      have hpos_coef : 0 ≤ 655360 * C_H * C_1 := by positivity
      calc
        655360 * C_H * C_1 * W ^ 7
          ≤ Real.exp (655360 * C_H * C_1) * Real.exp (7 * Ψ_W) :=
            mul_le_mul (self_le_exp _) hw7 (pow_nonneg hW_pos.le 7) (Real.exp_pos _).le
        _ = Real.exp (655360 * C_H * C_1 + 7 * Ψ_W) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((655360 * C_H * C_1 + 7) * Ψ_W) := by
            refine Real.exp_le_exp.mpr ?_
            have hle := le_mul_of_one_le_right hpos_coef hΨ_ge1
            linarith only [hle]
    have hf3 : (2 * B_0) ^ n ≤ Real.exp ((n_K * (2 * B_0)) * Ψ_W) := by
      calc
        (2 * B_0) ^ n ≤ (Real.exp (2 * B_0)) ^ n :=
          pow_le_pow_left₀ (by linarith only [hB0_pos]) (self_le_exp _) n
        _ = Real.exp (n_K * (2 * B_0)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((n_K * (2 * B_0)) * Ψ_W) :=
            Real.exp_le_exp.mpr
              (le_mul_of_one_le_right (mul_nonneg hn_rpos.le (by linarith only [hB0_pos])) hΨ_ge1)
    have hf4 : (m : ℝ) ^ r_gen ≤ Real.exp (C_W * Ψ_W) := by
      have hm_le_log : (m : ℝ) ≤ Real.log W := by linarith only [hm_le, hlogW_ge64]
      calc
        (m : ℝ) ^ r_gen ≤ (Real.log W) ^ r_gen :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_log r_gen
        _ = (Real.exp (Real.log (Real.log W))) ^ r_gen := by
            rw [Real.exp_log (by linarith only [hlogW_ge64])]
        _ = Real.exp ((r_gen : ℝ) * Real.log (Real.log W)) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (C_W * Ψ_W) := by
            apply Real.exp_le_exp.mpr
            have hm_rg := mul_le_mul_of_nonneg_right hr_gen_bound
              (zero_le_one.trans hloglogW_ge1)
            have hrw : (C_W * W / Real.log W) * Real.log (Real.log W) = C_W * Ψ_W := by
              dsimp only [Ψ_W]; ring
            rwa [hrw] at hm_rg
    have hf5 : ((544 * (L_bound + 2)) ^ n) ≤ Real.exp ((n_K * (3000 * C_W)) * Ψ_W) := by
      have hbase : 544 * (L_bound + 2) ≤ Real.exp ((3000 * C_W) * Ψ_W) := by
        have h1 : 544 * (L_bound + 2) ≤ (2176 * C_W) * W := by
          have hL_eq : L_bound = 1 + C_W * W := rfl
          have h3 : 3 ≤ 3 * (C_W * W) :=
            le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hCW_ge1 hW1)
          rw [hL_eq]
          linarith only [h3]
        calc
          544 * (L_bound + 2) ≤ (2176 * C_W) * W := h1
          _ ≤ Real.exp (2176 * C_W) * Real.exp Ψ_W :=
              mul_le_mul (self_le_exp _) hW_le_expΨ hW_pos.le (Real.exp_pos _).le
          _ = Real.exp (2176 * C_W + Ψ_W) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((3000 * C_W) * Ψ_W) := by
              refine Real.exp_le_exp.mpr ?_
              have ha : 2176 * C_W ≤ 2176 * C_W * Ψ_W :=
                le_mul_of_one_le_right (by linarith only [hCW_pos]) hΨ_ge1
              have hb : Ψ_W ≤ C_W * Ψ_W :=
                le_mul_of_one_le_left (by linarith only [hΨ_ge1]) hCW_ge1
              have hCWΨ : 0 ≤ C_W * Ψ_W := mul_nonneg hCW_pos.le hΨ_pos.le
              linarith only [ha, hb, hCWΨ]
      calc
        ((544 * (L_bound + 2)) ^ n) ≤ (Real.exp ((3000 * C_W) * Ψ_W)) ^ n :=
          pow_le_pow_left₀ (by linarith only [hL_pos]) hbase n
        _ = Real.exp ((n_K * (3000 * C_W)) * Ψ_W) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [n_K]; ring
    have hf6 : Real.exp G_net ≤ Real.exp (C_net * Ψ_W) := by
      apply Real.exp_le_exp.mpr
      dsimp only [G_net, Ψ_W]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv_le_Ψ hCnet_pos.le
    have hD_le :
        Denom ≤
          Real.exp ((n_K * (2 * B_0) + C_W + n_K * (3000 * C_W) + C_net) * Ψ_W) := by
      dsimp only [Denom]
      have hm34 := mul_le_mul hf3 hf4 (by positivity) (Real.exp_pos _).le
      have hm345 := mul_le_mul hm34 hf5 (by positivity) (by positivity)
      have hm3456 := mul_le_mul hm345 hf6 (by positivity) (by positivity)
      refine hm3456.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only []
    have hm12 := mul_le_mul hf1 hf2 (by positivity) (Real.exp_pos _).le
    have hall := mul_le_mul hm12 hD_le hDenom_pos.le (by positivity)
    refine hall.trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcoef :
        16 * C_W + (655360 * C_H * C_1 + 7) +
          (n_K * (2 * B_0) + C_W + n_K * (3000 * C_W) + C_net) ≤ C_star := by
      have hd : C_star = C_W + C_net + n_K * (2 * B_0 + 3000 * C_W) +
          655360 * C_H * C_1 + 16 * C_W + 32 := rfl
      linarith only [hd]
    have hmul := mul_le_mul_of_nonneg_right hcoef hΨ_pos.le
    linarith only [hmul]
  have hsqrt_sq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
    (Real.mul_self_sqrt hd_pos.le).symm
  have hkey :
      ((655360 * C_H * C_1 * W ^ 7) * Real.sqrt (d : ℝ)) * Denom ≤ (J : ℝ) := by
    have h1 := hprod_exp.trans hsqrt_d_ge
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (d : ℝ))
    rw [← hsqrt_sq] at h2
    have h3 :
        ((655360 * C_H * C_1 * W ^ 7) * Real.sqrt (d : ℝ)) * Denom =
          (((16 * C_W) * (655360 * C_H * C_1 * W ^ 7) * Denom) * Real.sqrt (d : ℝ)) /
            (16 * C_W) := by
      field_simp [(by positivity : 16 * C_W ≠ 0)]
    rw [h3]
    exact (div_le_div_of_nonneg_right h2 (by positivity)).trans hJ_ge_d
  have hcard_ge := hkey.trans hJset_after_cancel
  exact hLHS_le.trans (le_of_mul_le_mul_right hcard_ge hDenom_pos)

private lemma adelic_step7_contradiction {K : Type*} [Field K] [NumberField K]
    {W H_x H_y G_tot B_arch psi_height sum_eg sum_g : ℝ} {d q : ℕ}
    (hWK_le : abcRadFloor K ≤ W)
    (hHy_le_two : H_y ≤ 2 * H_x)
    (hd_ge16384 : 16384 ≤ d)
    (hHxd_hi : H_x / (d : ℝ) ≤ 2 * (abcScaleC1 K * W))
    (hG_le_2X0 : G_tot ≤ 2 * (abcScaleC1 K * W))
    (hGnet_le_diff :
      abcNetC K * W / Real.log W ≤ G_tot - (Module.finrank ℚ K : ℝ) * Real.log B_arch)
    (hsum_g_le : sum_g ≤ genConstantW K * W)
    (hsum_eg_le : sum_eg ≤ genConstantH K * H_y)
    (hq_pos : 0 < q)
    (hq_gt : d / 2 < q)
    (hadelic :
      (G_tot - (Module.finrank ℚ K : ℝ) * Real.log B_arch) / 2 ≤
        psi_height / (paramD (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log B_arch /
            ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 1) +
          30 * (Module.finrank ℚ K : ℝ) *
            ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 2) *
            (2 : ℝ) ^ (Nat.floor ((1 / 4) * Real.log W)))
    (hstep7 :
      psi_height ≤
        8 * sum_eg +
          (2 * (paramK (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) /
              (Nat.floor ((1 / 4) * Real.log W) : ℝ) + 2) * sum_g) :
    False := by
  obtain ⟨hW_pos, _, hW1, _, hlogW_ge64, _, _, _, _, _⟩ := large_W_scale_bounds hWK_le
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let C_W : ℝ := genConstantW K
  let C_H : ℝ := genConstantH K
  let C_1 : ℝ := abcScaleC1 K
  let C_net : ℝ := abcNetC K
  let G_net : ℝ := C_net * W / Real.log W
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hn_ge1 : (1 : ℝ) ≤ n_K := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hCW_ge1 : 1 ≤ C_W := one_le_genConstantW K
  have hCH_ge1 : 1 ≤ C_H := one_le_genConstantH K
  have hCH_pos : 0 < C_H := by linarith only [hCH_ge1]
  have hC1_ge4 : 4 ≤ C_1 := by
    have hd : C_1 = 4 * n_K := rfl
    linarith only [hd, hn_ge1]
  have hCnet_pos : 0 < C_net := by
    have hd : C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
    nlinarith only [hd, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm_ge1)
  have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
  have hm1_ge : (1 / 4) * Real.log W ≤ (m : ℝ) + 1 :=
    (Nat.lt_floor_add_one ((1 / 4) * Real.log W)).le
  have hm_ge_eighth : (1 / 8) * Real.log W ≤ (m : ℝ) := by linarith only [hm1_ge, hm_ge16, hlogW_ge64]
  have hq_ge_half : (d : ℝ) / 2 ≤ (q : ℝ) := by
    have hnat : d < 2 * q := by omega
    have hc : (d : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by
    dsimp only [paramD]
    positivity
  have hD_ge : ((m : ℝ) + 1) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) := by
    dsimp only [paramD]
    push_cast
    exact mul_le_mul_of_nonneg_left hq_ge_half (by positivity)
  have hrhs1 :
      psi_height / (paramD m q : ℝ) ≤ (256 * C_H * C_1 + 33 * C_W) * (W / Real.log W) := by
    have hnum_le :
        psi_height ≤ 8 * (C_H * H_y) + (2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W) :=
      hstep7.trans (add_le_add
        (mul_le_mul_of_nonneg_left hsum_eg_le (by norm_num))
        (mul_le_mul_of_nonneg_left hsum_g_le (by positivity)))
    have hp1 :
        8 * (C_H * H_y) / (paramD m q : ℝ) ≤ (256 * C_H * C_1) * (W / Real.log W) := by
      have hHy_d : H_y ≤ 4 * C_1 * W * (d : ℝ) := by
        have : H_x ≤ 2 * (C_1 * W) * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
        linarith only [hHy_le_two, this]
      have hD_lo : ((1 / 4) * Real.log W) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) :=
        (mul_le_mul_of_nonneg_right hm1_ge (by positivity)).trans hD_ge
      rw [div_le_iff₀ hD_pos]
      have hm := mul_le_mul_of_nonneg_left hD_lo
        (by positivity : 0 ≤ (256 * C_H * C_1) * (W / Real.log W))
      have hsimp :
          ((256 * C_H * C_1) * (W / Real.log W)) *
            (((1 / 4) * Real.log W) * ((d : ℝ) / 2)) =
          8 * (C_H * (4 * C_1 * W * (d : ℝ))) := by
        field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]
        ring
      rw [hsimp] at hm
      have hnum1 : 8 * (C_H * H_y) ≤ 8 * (C_H * (4 * C_1 * W * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHy_d hCH_pos.le) (by norm_num)
      exact hnum1.trans hm
    have hp2 :
        ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W)) / (paramD m q : ℝ) ≤
          (33 * C_W) * (W / Real.log W) := by
      have hKD : (paramK m q : ℝ) ≤ 2 * (paramD m q : ℝ) := by
        dsimp only [paramK, paramD]
        push_cast
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith only [hq0, hm2_r]
      have hD_log : 2 * Real.log W ≤ (paramD m q : ℝ) := by
        have hq8 : (8192 : ℝ) ≤ (d : ℝ) / 2 := by
          have : (16384 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge16384
          linarith only [this]
        have h1 := mul_le_mul hm1_ge hq8 (by norm_num) (by linarith only [hlogW_ge64])
        have h2 : ((m : ℝ) + 1) * 8192 ≤ ((m : ℝ) + 1) * ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hq8 (by positivity)
        linarith only [h1, h2, hD_ge]
      have hcoef :
          (2 * (paramK m q : ℝ) / (m : ℝ) + 2) / (paramD m q : ℝ) ≤ 33 / Real.log W := by
        have hsplit :
            (2 * (paramK m q : ℝ) / (m : ℝ) + 2) / (paramD m q : ℝ) =
              (2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ)) +
                2 / (paramD m q : ℝ) := by
          field_simp [hD_pos.ne', hm_pos.ne']
        rw [hsplit]
        have ha : (paramK m q : ℝ) / (paramD m q : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr hKD
        have hb : 2 / (m : ℝ) ≤ 16 / Real.log W := by
          rw [div_le_div_iff₀ hm_pos (by linarith only [hlogW_ge64])]
          linarith only [hm_ge_eighth]
        have hc : 2 / (paramD m q : ℝ) ≤ 1 / Real.log W := by
          rw [div_le_div_iff₀ hD_pos (by linarith only [hlogW_ge64])]
          linarith only [hD_log]
        have hab : (2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ)) ≤ 32 / Real.log W := by
          calc
            (2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ))
              ≤ (16 / Real.log W) * 2 := mul_le_mul hb ha (by positivity) (by positivity)
            _ = 32 / Real.log W := by ring
        linarith only [hab, hc, show (32 : ℝ) / Real.log W + 1 / Real.log W = 33 / Real.log W by ring]
      calc
        ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W)) / (paramD m q : ℝ)
          = ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) / (paramD m q : ℝ)) * (C_W * W) := by ring
        _ ≤ (33 / Real.log W) * (C_W * W) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (33 * C_W) * (W / Real.log W) := by ring
    have hdiv_sum :
        psi_height / (paramD m q : ℝ) ≤
          8 * (C_H * H_y) / (paramD m q : ℝ) +
            ((2 * (paramK m q : ℝ) / (m : ℝ) + 2) * (C_W * W)) / (paramD m q : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum_le hD_pos.le
    linarith only [hdiv_sum, hp1, hp2]
  have hrhs2 :
      n_K * Real.log B_arch / ((m : ℝ) + 1) ≤ (8 * C_1) * (W / Real.log W) := by
    have hlogB_le : n_K * Real.log B_arch ≤ 2 * C_1 * W := by
      have h1 : n_K * Real.log B_arch ≤ G_tot := by
        have h0 : 0 ≤ G_net := by dsimp only [G_net]; positivity
        linarith only [hGnet_le_diff, h0]
      have h2 : G_tot ≤ 2 * C_1 * W := by linarith only [hG_le_2X0]
      exact h1.trans h2
    calc
      n_K * Real.log B_arch / ((m : ℝ) + 1)
        ≤ (2 * C_1 * W) / ((1 / 4) * Real.log W) :=
          div_le_div₀ (by positivity) hlogB_le (by positivity) hm1_ge
      _ = (8 * C_1) * (W / Real.log W) := by
          field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]
          ring
  have hrhs3 :
      30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ (30 * n_K) * (W / Real.log W) := by
    have hm_pow := m_add_two_mul_two_pow_le_div_log hW1 hlogW_ge64 hm_le
    calc
      30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m
        = (30 * n_K) * (((m : ℝ) + 2) * (2 : ℝ) ^ m) := by ring
      _ ≤ (30 * n_K) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_left hm_pow (by positivity)
  have hlhs_ge : (C_net / 2) * (W / Real.log W) ≤ (G_tot - n_K * Real.log B_arch) / 2 := by
    have h1 : G_net / 2 ≤ (G_tot - n_K * Real.log B_arch) / 2 := by linarith only [hGnet_le_diff]
    have hrw : G_net / 2 = (C_net / 2) * (W / Real.log W) := by
      dsimp only [G_net]; ring
    rwa [← hrw]
  have hWdiv_pos : 0 < W / Real.log W := div_pos hW_pos (by linarith only [hlogW_ge64])
  have hcomb_coef :
      (C_net / 2) * (W / Real.log W) ≤
        (256 * C_H * C_1 + 33 * C_W + 8 * C_1 + 30 * n_K) * (W / Real.log W) := by
    have hadelic' :
        (G_tot - n_K * Real.log B_arch) / 2 ≤
          psi_height / (paramD m q : ℝ) +
            n_K * Real.log B_arch / ((m : ℝ) + 1) +
            30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m := hadelic
    linarith only [hlhs_ge, hadelic', hrhs1, hrhs2, hrhs3]
  have hcoef_le := le_of_mul_le_mul_right hcomb_coef hWdiv_pos
  have hCnet_def :
      C_net = 2048 * C_H * C_1 + 64 * C_1 + 128 * C_W + 128 * n_K := rfl
  nlinarith only [hcoef_le, hCnet_def, hCH_ge1, hC1_ge4, hCW_ge1, hn_ge1]

/-- Core contradiction theorem at radical scale `W = max (logarithmicRadical x) (abcRadFloor K)`:
proves `Height.logHeight₁ x ≤ Real.exp (abcMainExpC K * (W * Real.log (Real.log W) / Real.log W))`. -/
theorem logHeight₁_le_exp_at_large_W {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let W : ℝ := max (logarithmicRadical x) (abcRadFloor K)
    Height.logHeight₁ x ≤
      Real.exp (abcMainExpC K * (W * Real.log (Real.log W) / Real.log W)) := by
  intro W
  by_contra h_gt
  push Not at h_gt
  have hW_rad : logarithmicRadical x ≤ W := le_max_left _ _
  have hWK_le : abcRadFloor K ≤ W := le_max_right _ _
  obtain ⟨hW_pos, hW_ge16, _, _, hlogW_ge64, _, _, _, _, _⟩ := large_W_scale_bounds hWK_le
  obtain ⟨hHx_ge_20CWW, hHy_ge_half, hHy_le_two, hz0, hz1,
      hd_ge16384, hd_le_ratio, hHxd_lo, hHxd_hi, hsqrt_d_ge⟩ :=
    large_height_dyadic_bounds hx0 hx1 hWK_le h_gt
  let d : ℕ := Nat.floor (Height.logHeight₁ x / (abcScaleC1 K * W))
  have hd_ge1 : 1 ≤ d := by change 1 ≤ Nat.floor _; omega
  -- Generator decomposition
  obtain ⟨r_gen, g, e, A, _, hA_pos, hg_ne, hz_prod, hg_vx,
      hr_gen_bound, hsum_g_le, hsum_eg_le, _, hA_lower, hA_upper⟩ :=
    exists_generator_decomposition hx0 hx1 hz1 hW_ge16 hW_rad
  have hA_ge10 : 10 ≤ A := by
    have hM1 : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
    have hCW_pos : 0 < genConstantW K := zero_lt_one.trans_le (one_le_genConstantW K)
    have h1 : 10 * (genConstantW K * W) ≤ (fieldExponent K : ℝ) * Height.logHeight₁ (abcInvolution x) := by
      calc
        10 * (genConstantW K * W) ≤ 1 * (Height.logHeight₁ x / 2) := by linarith only [hHx_ge_20CWW]
        _ ≤ (fieldExponent K : ℝ) * Height.logHeight₁ (abcInvolution x) :=
          mul_le_mul hM1 hHy_ge_half (by positivity) (by positivity)
    have h2 : 10 * (genConstantW K * W) ≤ (A : ℝ) * (genConstantW K * W) := h1.trans hA_lower
    have hA_r : (10 : ℝ) ≤ (A : ℝ) := le_of_mul_le_mul_right h2 (mul_pos hCW_pos hW_pos)
    exact_mod_cast hA_r
  have hJ_ge1 : 1 ≤ A / 4 := by omega
  -- Proximity data at scale d
  obtain ⟨S_fin, e_fin, g_arch, hS_vx, _, hδ_bounds, hδ_log_eq,
      hv_prox_z, hg_nn, hw_active_z, hG_lo, hG_hi⟩ :=
    extract_proximity_data hx0 hx1 hW_rad hd_ge1
  let δ_fin : NumberField.FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let G_tot : ℝ :=
    (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
  have hG_lo_X0 :
      abcScaleC1 K * W - (Module.finrank ℚ K : ℝ) * W -
        (Module.finrank ℚ K : ℝ) * Real.log (8 * (fieldExponent K : ℝ)) ≤ G_tot :=
    (sub_le_sub_right (sub_le_sub_right hHxd_lo _) _).trans hG_lo
  have hG_le_2X0 : G_tot ≤ 2 * (abcScaleC1 K * W) := hG_hi.trans hHxd_hi
  obtain ⟨hR_ge1, hB_ge1, hGnet_le_diff, hG_gt_shell, hR_pow⟩ :=
    shell_box_budget_bounds hWK_le hG_lo_X0
  let R_box : ℕ := shellBoxRadius K W G_tot
  let B_arch : ℝ := shellArchFactor K * (R_box : ℝ)
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hμ_ge1 : 1 ≤ m := by omega
  -- Nearest-integer generator exponents and simultaneous adelic pigeonhole
  let f : ℕ → Fin r_gen → ℤ :=
    fun j ℓ => ⌊(e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2⌋
  let p_err : ℕ → Fin r_gen → ℝ :=
    fun j ℓ => (f j ℓ : ℝ) - (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ))
  have hfp : ∀ (j : ℕ) (ℓ : Fin r_gen),
      (f j ℓ : ℝ) = (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j ℓ := by
    intro j ℓ; dsimp only [p_err]; ring
  have hp_err : ∀ j ∈ Finset.Icc 1 (A / 4), ∀ ℓ : Fin r_gen,
      -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2 := by
    intro j _ ℓ
    dsimp only [p_err, f]
    have h1 := Int.floor_le ((e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2)
    exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have hp_abs : ∀ j ∈ Finset.Icc 1 (A / 4), ∀ ℓ : Fin r_gen, |p_err j ℓ| ≤ 1 / 2 :=
    fun j hj ℓ => abs_le.mpr ⟨by linarith only [(hp_err j hj ℓ).1], (hp_err j hj ℓ).2⟩
  have hL_one : 1 ≤ 1 + genConstantW K * W :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (one_le_genConstantW K)) hW_pos.le)
  have hL_log : ∀ j ∈ Finset.Icc 1 (A / 4), ∀ w : NumberField.InfinitePlace K,
      0 < g_arch w →
        |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)))| ≤
          1 + genConstantW K * W := by
    intro j hj w hgw
    obtain ⟨hw_lo, hw_hi, _⟩ := hw_active_z w hgw
    exact active_log_generator_prod_le g hg_ne e hz_prod hA_pos f p_err hfp hp_abs
      hsum_g_le hj hw_lo hw_hi
  have hg_unit_S : ∀ v ∈ S_fin, ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1 :=
    fun v hv ℓ => hg_vx v (hS_vx v hv) ℓ
  obtain ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_raw,
      hρ_ne, hw_ρ_le, hp_diff_pair, hv_res_pair, hw_arch_pair⟩ :=
    exists_shell_pigeonhole g hg_ne hJ_ge1 hμ_ge1 f p_err hp_err
      S_fin e_fin hg_unit_S g_arch hg_nn hL_one hL_log hR_ge1 hG_gt_shell
  have hN_large := pigeonhole_card_ge_arc_threshold hWK_le hHy_ge_half hHy_le_two
    hr_gen_bound hA_lower hA_upper hA_ge10 hd_ge1 hd_le_ratio hHxd_hi hsqrt_d_ge
    hR_pow hJset_card_raw
  -- Prime q ∈ (d / 2, d] and Fejér arc points
  obtain ⟨j_star, hj_star⟩ := hJset_ne
  have hJ_range : ∀ j ∈ Jset, 1 ≤ j ∧ j ≤ A / 4 :=
    fun j hj => Finset.mem_Icc.mp (hJset_sub hj)
  obtain ⟨q, j_sel, v_vec, hq_prime, hq_gt, hq_le, hj_mem, hv_mod, hv_approx, hv_le_real⟩ :=
    exists_good_prime_and_arc_points hA_pos hm_ge2 hd_ge16384 hj_star hJ_range hN_large
  have hv_le_int : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ) := by
    intro i
    have hr := hv_le_real i
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  -- Assemble ρ_star, ρ, ϖ and combine Adelic Lemma H + Step 7
  let z_tilde : K := (abcInvolution x) ^ fieldExponent K
  let ρ_star : K := ((ρ_map j_star : 𝓞 K) : K)
  let ρ : Fin m → K := fun i => ((ρ_map (j_sel i) : 𝓞 K) : K)
  let ϖ : Fin m → K :=
    fun i => ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f (j_sel i) ℓ - f j_star ℓ)
  have hρ_star_ne : ρ_star ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne j_star hj_star)
  have hρ_i_ne : ∀ i : Fin m, ρ i ≠ 0 :=
    fun i => NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne (j_sel i) (hj_mem i))
  have hϖ_ne : ∀ i : Fin m, ϖ i ≠ 0 :=
    fun _ => Finset.prod_ne_zero_iff.mpr fun ℓ _ =>
      zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
  have hv_int_star : ∀ v : NumberField.FinitePlace K, v ρ_star ≤ 1 := by
    intro v
    dsimp only [ρ_star]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map j_star)
  have hv_int_ρ : ∀ (v : NumberField.FinitePlace K) (i : Fin m), v (ρ i) ≤ 1 := by
    intro v i
    dsimp only [ρ]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map (j_sel i))
  have hv_unit_z : ∀ v ∈ S_fin, v z_tilde = 1 := by
    intro v hv
    dsimp only [z_tilde]
    rw [hz_prod, map_prod]
    refine Finset.prod_eq_one fun ℓ _ => ?_
    rw [map_zpow₀, hg_unit_S v hv ℓ, one_zpow]
  have hv_unit_ϖ : ∀ v ∈ S_fin, ∀ i : Fin m, v (ϖ i) = 1 := by
    intro v hv i
    dsimp only [ϖ]
    rw [map_prod]
    refine Finset.prod_eq_one fun ℓ _ => ?_
    rw [map_zpow₀, hg_unit_S v hv ℓ, one_zpow]
  have hv_prox_zq : ∀ v ∈ S_fin, v (z_tilde - 1) ≤ (δ_fin v) ^ q :=
    fun v hv => hv_prox_z v hv q hq_le
  have hv_prox_f : ∀ v ∈ S_fin, ∀ i : Fin m, v (ρ i * ϖ i - ρ_star) ≤ δ_fin v :=
    fun v hv i => hv_res_pair (j_sel i) (hj_mem i) j_star hj_star v hv
  have hw_ρs : ∀ w : NumberField.InfinitePlace K, w ρ_star ≤ B_arch :=
    fun w => hw_ρ_le j_star hj_star w
  have hw_ρ : ∀ (w : NumberField.InfinitePlace K) (i : Fin m), w (ρ i) ≤ B_arch :=
    fun w i => hw_ρ_le (j_sel i) (hj_mem i) w
  have hw_active : ∀ w : NumberField.InfinitePlace K, 0 < g_arch w →
      1 / 2 ≤ w z_tilde ∧
      w (z_tilde - 1) ≤ Real.exp (-(q : ℝ) * g_arch w) ∧
      ∀ i : Fin m, w (ρ i * ϖ i / ρ_star - 1) ≤ Real.exp (-g_arch w) := by
    intro w hgw
    obtain ⟨hlo, _, hsub⟩ := hw_active_z w hgw
    exact ⟨hlo, hsub q hq_le, fun i => hw_arch_pair (j_sel i) (hj_mem i) j_star hj_star w hgw⟩
  have hadelic := adelic_height_determinant_bound
    hm_ge2 hq_prime hv_le_int hv_mod hz0 hz1 hϖ_ne hρ_star_ne hρ_i_ne
    hv_int_star hv_int_ρ S_fin δ_fin
    (fun v hv => (hδ_bounds v hv).1) (fun v hv => (hδ_bounds v hv).2)
    hv_unit_z hv_unit_ϖ hv_prox_zq hv_prox_f hB_ge1 hw_ρs hw_ρ g_arch hg_nn hw_active
  dsimp only at hadelic
  rw [hδ_log_eq] at hadelic
  have hstep7 := logHeight_pastenPsi_le
    hm_ge2 hq_prime.two_le hv_le_int hA_pos hμ_ge1 g hg_ne e hz_prod f p_err hfp
    (fun _ => rfl)
    (fun i ℓ => hp_diff_pair (j_sel i) (hj_mem i) j_star hj_star ℓ)
    hv_approx
  exact adelic_step7_contradiction hWK_le hHy_le_two hd_ge16384 hHxd_hi hG_le_2X0
    hGnet_le_diff hsum_g_le hsum_eg_le hq_prime.pos hq_gt hadelic hstep7

/-- **Quantitative Unconditional Sub-Exponential `abc` Bound over Arbitrary Number Fields**:
For every algebraic number field `K` (`[Field K] [NumberField K]`), there exists an explicit field
constant `C_K > 0` such that for all `x ∈ K \ {0, 1}` with
`W = max (logarithmicRadical x) 16`,
`Real.posLog (absoluteLogHeight x) ≤ C_K * (W * Real.log (Real.log W) / Real.log W)`.

This strictly breaks the published Győry–Yu (2006) / Győry (2008, 2022) exponential barrier
`log⁺ h_K(x) ≪_K log rad_K(x)` over general number fields `K` with zero hypotheses on class number
or unit rank. -/
theorem number_field_abc_subexponential_quantitative
    (K : Type*) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ x : K, x ≠ 0 → x ≠ 1 →
        let W := max (logarithmicRadical x) 16
        Real.posLog (absoluteLogHeight x) ≤
          C_K * (W * Real.log (Real.log W) / Real.log W) := by
  let W_K : ℝ := abcRadFloor K
  have hLK_ge64 : 64 ≤ abcLogFloor K := by
    unfold abcLogFloor
    have hCn : 0 < abcNetC K := by
      unfold abcNetC abcScaleC1
      have hW := one_le_genConstantW K
      have hH := one_le_genConstantH K
      have hn := finrank_rat_cast_pos K
      nlinarith
    have h1 : 0 ≤ abcNetC K / (Module.finrank ℚ K : ℝ) :=
      div_nonneg hCn.le (finrank_rat_cast_pos K).le
    have h2 : 0 ≤ Real.log (8 * (fieldExponent K : ℝ)) := by
      have : (1 : ℝ) ≤ (fieldExponent K : ℝ) := Nat.one_le_cast.mpr (fieldExponent_pos K)
      exact Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (2 * shellArchFactor K) := by
      have := shellArchFactor_ge_four K
      exact Real.log_nonneg (by linarith)
    linarith
  have hWK_ge16 : 16 ≤ W_K := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero); linarith
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (abcLogFloor K) := Real.exp_le_exp.mpr (by linarith)
  have hΨ_WK_ge2 : 2 ≤ W_K * Real.log (Real.log W_K) / Real.log W_K :=
    two_le_W_mul_log_log_div_log hWK_ge16
  have hMain_pos : 0 < abcMainExpC K := by
    unfold abcMainExpC abcStarC abcNetC abcScaleC1
    have hW := one_le_genConstantW K
    have hH := one_le_genConstantH K
    have hB := shellArchFactor_ge_four K
    have hn := finrank_rat_cast_pos K
    nlinarith
  let C_K : ℝ :=
    abcMainExpC K * (1 + (W_K * Real.log (Real.log W_K) / Real.log W_K))
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; nlinarith
  refine ⟨C_K, hCK_pos, ?_⟩
  intro x hx0 hx1 W₀
  have hW₀_ge16 : 16 ≤ W₀ := le_max_right _ _
  have hΨ_W₀_ge2 : 2 ≤ W₀ * Real.log (Real.log W₀) / Real.log W₀ :=
    two_le_W_mul_log_log_div_log hW₀_ge16
  have hexp_bound := logHeight₁_le_exp_at_large_W hx0 hx1
  dsimp only at hexp_bound
  set W : ℝ := max (logarithmicRadical x) W_K
  have hW_ge16 : 16 ≤ W := hWK_ge16.trans (le_max_right _ _)
  have hΨ_W_nn : 0 ≤ W * Real.log (Real.log W) / Real.log W := by
    have := two_le_W_mul_log_log_div_log hW_ge16
    linarith
  -- Bound posLog (absoluteLogHeight x) ≤ abcMainExpC K * (W * log (log W) / log W)
  have habs_le_exp :
      absoluteLogHeight x ≤
        Real.exp (abcMainExpC K * (W * Real.log (Real.log W) / Real.log W)) := by
    unfold absoluteLogHeight
    have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
      Nat.one_le_cast.mpr (finrank_rat_pos K)
    exact (div_le_self (Height.zero_le_logHeight₁ x) hn1).trans hexp_bound
  have hposLog_le :
      Real.posLog (absoluteLogHeight x) ≤
        abcMainExpC K * (W * Real.log (Real.log W) / Real.log W) := by
    rw [Real.posLog_eq_log_max_one (absoluteLogHeight_nonneg x)]
    have hmax_le :
        max 1 (absoluteLogHeight x) ≤
          Real.exp (abcMainExpC K * (W * Real.log (Real.log W) / Real.log W)) :=
      max_le (Real.one_le_exp (mul_nonneg hMain_pos.le hΨ_W_nn)) habs_le_exp
    have hlog := Real.log_le_log (lt_max_of_lt_left zero_lt_one) hmax_le
    rwa [Real.log_exp] at hlog
  -- Case split on logarithmicRadical x ≤ W_K vs W_K < logarithmicRadical x
  rcases le_or_gt (logarithmicRadical x) W_K with hsmall | hlarge
  · have hW_eq : W = W_K := max_eq_right hsmall
    rw [hW_eq] at hposLog_le
    calc
      Real.posLog (absoluteLogHeight x)
        ≤ abcMainExpC K * (W_K * Real.log (Real.log W_K) / Real.log W_K) := hposLog_le
      _ = (abcMainExpC K * ((W_K * Real.log (Real.log W_K) / Real.log W_K) / 2)) * 2 := by
          ring
      _ ≤ (abcMainExpC K * ((W_K * Real.log (Real.log W_K) / Real.log W_K) / 2)) *
            (W₀ * Real.log (Real.log W₀) / Real.log W₀) := by
          refine mul_le_mul_of_nonneg_left hΨ_W₀_ge2 ?_
          have : 0 ≤ W_K * Real.log (Real.log W_K) / Real.log W_K := by linarith
          positivity
      _ ≤ C_K * (W₀ * Real.log (Real.log W₀) / Real.log W₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          dsimp only [C_K]
          nlinarith
  · have hW_eq : W = logarithmicRadical x := max_eq_left hlarge.le
    have hW₀_eq : W₀ = logarithmicRadical x :=
      max_eq_left (hWK_ge16.trans hlarge.le)
    rw [hW_eq, ← hW₀_eq] at hposLog_le
    refine hposLog_le.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    dsimp only [C_K]
    nlinarith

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
  obtain ⟨C_K, hCK_pos, hquant⟩ := number_field_abc_subexponential_quantitative K
  intro ε hε
  let W_ε : ℝ := max 16 (Real.exp ((2 * C_K / ε) ^ 2 + 1))
  have hWε_ge16 : 16 ≤ W_ε := le_max_left _ _
  let C : ℝ := Real.exp (C_K * W_ε)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro x hx0 hx1
  have hq := hquant x hx0 hx1
  dsimp only at hq
  set W₀ : ℝ := max (logarithmicRadical x) 16
  have hrad_nn : 0 ≤ logarithmicRadical x := logarithmicRadical_nonneg x
  rcases le_or_gt (logarithmicRadical x) W_ε with hsmall | hlarge
  · have hW₀_le : W₀ ≤ W_ε := max_le hsmall hWε_ge16
    have hW₀_ge16 : 16 ≤ W₀ := le_max_right _ _
    have hlogW₀_ge2 : 2 ≤ Real.log W₀ := by
      have hexp2_le16 : Real.exp 2 ≤ 16 := by
        have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hexp2_le16.trans hW₀_ge16
    have hratio_le1 : Real.log (Real.log W₀) / Real.log W₀ ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log W₀))
      rwa [Real.exp_log (by linarith)] at h
    have hΨ₀_le_Wε : W₀ * Real.log (Real.log W₀) / Real.log W₀ ≤ W_ε := by
      rw [mul_div_assoc]
      calc
        W₀ * (Real.log (Real.log W₀) / Real.log W₀)
          ≤ W₀ * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith)
        _ = W₀ := mul_one W₀
        _ ≤ W_ε := hW₀_le
    have hpos_le : Real.posLog (absoluteLogHeight x) ≤ C_K * W_ε :=
      hq.trans (mul_le_mul_of_nonneg_left hΨ₀_le_Wε hCK_pos.le)
    calc
      absoluteLogHeight x ≤ Real.exp (Real.posLog (absoluteLogHeight x)) :=
        self_le_exp_posLog _
      _ ≤ C := Real.exp_le_exp.mpr hpos_le
      _ ≤ C * Real.exp (ε * logarithmicRadical x) :=
        le_mul_of_one_le_right (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg hε.le hrad_nn))
  · have hW₀_eq : W₀ = logarithmicRadical x :=
      max_eq_left (hWε_ge16.trans hlarge.le)
    have hexp_le_rad : Real.exp ((2 * C_K / ε) ^ 2 + 1) ≤ W₀ := by
      rw [hW₀_eq]
      exact (le_max_right 16 _).trans hlarge.le
    have hlogW₀_ge : (2 * C_K / ε) ^ 2 + 1 ≤ Real.log W₀ := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le_rad
      rwa [Real.log_exp] at h
    have hlogW₀_ge1 : 1 ≤ Real.log W₀ := by
      have : 0 ≤ (2 * C_K / ε) ^ 2 := sq_nonneg _
      linarith
    have hsqrt_log_ge : 2 * C_K / ε ≤ Real.sqrt (Real.log W₀) := by
      have h1 : (2 * C_K / ε) ^ 2 ≤ Real.log W₀ := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hloglog_div : Real.log (Real.log W₀) / Real.log W₀ ≤ 1 / Real.sqrt (Real.log W₀) := by
      have hsq := log_le_sqrt_of_one_le hlogW₀_ge1
      have hsr_pos : 0 < Real.sqrt (Real.log W₀) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_div_iff₀ (by linarith) hsr_pos, one_mul]
      calc
        Real.log (Real.log W₀) * Real.sqrt (Real.log W₀)
          ≤ Real.sqrt (Real.log W₀) * Real.sqrt (Real.log W₀) :=
            mul_le_mul_of_nonneg_right hsq hsr_pos.le
        _ = Real.log W₀ := Real.mul_self_sqrt (by linarith)
    have hCK_ratio_le : C_K * (Real.log (Real.log W₀) / Real.log W₀) ≤ ε := by
      have hsr_pos : 0 < Real.sqrt (Real.log W₀) := Real.sqrt_pos.mpr (by linarith)
      have h1 : 1 / Real.sqrt (Real.log W₀) ≤ ε / (2 * C_K) := by
        rw [div_le_div_iff₀ hsr_pos (by positivity), one_mul]
        exact (div_le_iff₀ hε).mp hsqrt_log_ge |> fun h => by linarith
      calc
        C_K * (Real.log (Real.log W₀) / Real.log W₀)
          ≤ C_K * (1 / Real.sqrt (Real.log W₀)) :=
            mul_le_mul_of_nonneg_left hloglog_div hCK_pos.le
        _ ≤ C_K * (ε / (2 * C_K)) :=
            mul_le_mul_of_nonneg_left h1 hCK_pos.le
        _ = ε / 2 := by field_simp [hCK_pos.ne']
        _ ≤ ε := by linarith
    have hpos_le_ε : Real.posLog (absoluteLogHeight x) ≤ ε * logarithmicRadical x := by
      have hrw :
          C_K * (W₀ * Real.log (Real.log W₀) / Real.log W₀) =
            (C_K * (Real.log (Real.log W₀) / Real.log W₀)) * logarithmicRadical x := by
        rw [hW₀_eq]; ring
      rw [hrw] at hq
      exact hq.trans (mul_le_mul_of_nonneg_right hCK_ratio_le hrad_nn)
    have hC_ge1 : 1 ≤ C := Real.one_le_exp (mul_nonneg hCK_pos.le (by linarith))
    calc
      absoluteLogHeight x ≤ Real.exp (Real.posLog (absoluteLogHeight x)) :=
        self_le_exp_posLog _
      _ ≤ 1 * Real.exp (ε * logarithmicRadical x) := by
        rw [one_mul]
        exact Real.exp_le_exp.mpr hpos_le_ε
      _ ≤ C * Real.exp (ε * logarithmicRadical x) :=
        mul_le_mul_of_nonneg_right hC_ge1 (Real.exp_pos _).le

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
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hsub⟩ := number_field_abc_subexponential K ε hε
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro a b c ha hb hc habc
  let x : K := a / c
  have hx0 : x ≠ 0 := div_ne_zero ha hc
  have h1x_eq : 1 - x = b / c := by
    dsimp only [x]
    rw [one_sub_div hc, ← habc, add_sub_cancel_left]
  have h1x_ne : 1 - x ≠ 0 := by
    rw [h1x_eq]
    exact div_ne_zero hb hc
  have hx1 : x ≠ 1 := fun h => h1x_ne (by rw [h, sub_self])
  have hx_bound := hsub x hx0 hx1
  -- Relate Height.logHeight ![a, b, c] to Height.logHeight ![x, 1 - x, 1]
  let t : Fin 3 → K := ![x, 1 - x, 1]
  have hsmul : (c⁻¹) • ![a, b, c] = t := by
    ext i
    fin_cases i
    · simp only [t, x, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp [hc]
    · simp only [t, h1x_eq, Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hc]
    · simp [t, hc]
  have hlog_eq : Height.logHeight ![a, b, c] = Height.logHeight t := by
    rw [← Height.logHeight_smul_eq_logHeight ![a, b, c] (inv_ne_zero hc), hsmul]
  have ht_ne : t ≠ 0 := by
    refine Function.ne_iff.mpr ⟨2, ?_⟩
    simp [t]
  -- Bound Height.mulHeight t ≤ 2 ^ [K : ℚ] * Height.mulHeight₁ x
  have harch_pt :
      ∀ w : NumberField.InfinitePlace K,
        (⨆ i : Fin 3, w (t i)) ≤ 2 * max (w x) 1 := by
    intro w
    have hmax1 : 1 ≤ max (w x) 1 := le_max_right _ _
    have hmaxx : w x ≤ max (w x) 1 := le_max_left _ _
    refine ciSup_le fun i => ?_
    fin_cases i
    · simp only [t, Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have htri : w (1 - x) ≤ w (1 : K) + w (-x) := by
        rw [sub_eq_add_neg]
        exact w.val.add_le 1 (-x)
      have hneg : w (-x) = w x := w.val.map_neg x
      rw [map_one, hneg] at htri
      linarith
    · simp only [t, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        map_one]
      linarith
  have harch_prod :
      (∏ w : NumberField.InfinitePlace K, (⨆ i : Fin 3, w (t i)) ^ w.mult) ≤
        (2 : ℝ) ^ (Module.finrank ℚ K) *
          ∏ w : NumberField.InfinitePlace K, (max (w x) 1) ^ w.mult := by
    calc
      (∏ w : NumberField.InfinitePlace K, (⨆ i : Fin 3, w (t i)) ^ w.mult)
        ≤ ∏ w : NumberField.InfinitePlace K, (2 * max (w x) 1) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg ?_ _) fun w _ => ?_
          · exact Real.iSup_nonneg_of_nonnegHomClass w.val t
          · exact pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w.val t) (harch_pt w) _
      _ = (2 : ℝ) ^ (Module.finrank ℚ K) *
            ∏ w : NumberField.InfinitePlace K, (max (w x) 1) ^ w.mult := by
          simp_rw [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            NumberField.InfinitePlace.sum_mult_eq]
  have hfin_pt :
      ∀ v : NumberField.FinitePlace K,
        (⨆ i : Fin 3, v (t i)) ≤ max (v x) 1 := by
    intro v
    refine ciSup_le fun i => ?_
    fin_cases i
    · simp only [t, Fin.zero_eta, Matrix.cons_val_zero]
      exact le_max_left _ _
    · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hna : v (1 - x) ≤ max (v (1 : K)) (v (-x)) := by
        rw [sub_eq_add_neg]
        exact NumberField.FinitePlace.add_le v 1 (-x)
      rw [map_one, map_neg_eq_map, max_comm] at hna
      exact hna
    · simp only [t, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        map_one]
      exact le_max_right _ _
  have hsupp_t :
      (fun v : NumberField.FinitePlace K => ⨆ i : Fin 3, v (t i)).HasFiniteMulSupport := by
    refine Function.HasFiniteMulSupport.iSup fun i => ?_
    fin_cases i
    · exact NumberField.FinitePlace.hasFiniteMulSupport hx0
    · exact NumberField.FinitePlace.hasFiniteMulSupport h1x_ne
    · exact NumberField.FinitePlace.hasFiniteMulSupport one_ne_zero
  have hsupp_x :
      (fun v : NumberField.FinitePlace K => max (v x) 1).HasFiniteMulSupport := by
    refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport hx0) fun v hv => ?_
    rw [Function.mem_mulSupport] at hv ⊢
    intro hv1
    apply hv
    rw [hv1, max_self]
  have hfin_prod :
      (∏ᶠ v : NumberField.FinitePlace K, ⨆ i : Fin 3, v (t i)) ≤
        ∏ᶠ v : NumberField.FinitePlace K, max (v x) 1 :=
    finprod_le_finprod₀ hsupp_t
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t) hsupp_x hfin_pt
  have hmul_le :
      Height.mulHeight t ≤ (2 : ℝ) ^ (Module.finrank ℚ K) * Height.mulHeight₁ x := by
    rw [NumberField.mulHeight_eq ht_ne, NumberField.mulHeight₁_eq x, ← mul_assoc]
    exact mul_le_mul harch_prod hfin_prod
      (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t)
      (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))
  have hlog_le :
      Height.logHeight t ≤
        (Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ x := by
    rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
    have hlog := Real.log_le_log (Height.mulHeight_pos t) hmul_le
    rwa [Real.log_mul (by positivity) (Height.mulHeight₁_ne_zero x), Real.log_pow] at hlog
  have hdiv_le :
      Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ) ≤
        Real.log 2 + absoluteLogHeight x := by
    rw [hlog_eq]
    have hn_pos := finrank_rat_cast_pos K
    calc
      Height.logHeight t / (Module.finrank ℚ K : ℝ)
        ≤ ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ x) /
            (Module.finrank ℚ K : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = Real.log 2 + absoluteLogHeight x := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
          rfl
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_ge1 : 1 ≤ Real.exp (ε * logarithmicRadical x) :=
    Real.one_le_exp (mul_nonneg hε.le (logarithmicRadical_nonneg x))
  calc
    Height.logHeight ![a, b, c] / (Module.finrank ℚ K : ℝ)
      ≤ Real.log 2 + absoluteLogHeight x := hdiv_le
    _ ≤ 1 * Real.exp (ε * logarithmicRadical x) +
          C₀ * Real.exp (ε * logarithmicRadical x) :=
        add_le_add (by linarith) hx_bound
    _ = (C₀ + 1) * Real.exp (ε * logarithmicRadical (a / c)) := by
        dsimp only [x]; ring

end NumberFieldSubexponentialAbc
