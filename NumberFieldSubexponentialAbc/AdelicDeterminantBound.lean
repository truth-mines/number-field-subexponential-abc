module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.NumberTheory.Height.NumberField
public import NumberFieldSubexponentialAbc.WeightedInjectivity
import Mathlib.Algebra.FiniteSupport.Basic
/-!
# Adelic Determinant Contraction and Projective Height Inequality over Number Fields

This module generalizes Pasten's Section 3 height-determinant inequality from `ℚ` to an arbitrary
algebraic number field `K` (`[Field K] [NumberField K]`) with no class-number or unit-rank
restrictions and no coprimality assumption between the auxiliary shell multiplier `ρ_*` and the
modulus ideal.

## Main Results
* `pastenRowC_eq_binomial_sum`: exact finite binomial expansion of `pastenRowC` around `z̃ = 1` and
  `f_i = ρ_i * ϖ_i / ρ_* = 1` on `gridS`.
* `det_reducedPastenSubmatrix_eq`: row-reducing the `C_β` block against the `A_{r, ν}` block
  preserves the square minor determinant while isolating weighted-degree `≥ D` terms.
* `finitePlace_det_le_active` & `infinitePlace_det_le`: ultrametric and archimedean Leibniz
  contraction bounds at active and inactive places of `K` (handling arbitrary `v(ρ_*) ≤ 1` via an
  automatic `δ ≤ v(ρ_*)` vs. `v(ρ_*) < δ` split).
* `adelic_height_determinant_bound`: global Product Formula (`NumberField.prod_abs_eq_one`)
  height lower bound on `Height.logHeight (pastenPsi m q v z_tilde ϖ)`.
-/

set_option autoImplicit false

@[expose] public section

namespace NumberFieldSubexponentialAbc

open scoped Finset BigOperators Matrix

/-! ## Section 1: Finite Binomial Expansion of `pastenRowC` and Row-Reduced Submatrix -/

/-- Full finite index box `[0, 2 K₀ + 4] × {ν : |ν| ≤ K₀ ∧ β ≤ ν}` for the binomial expansion of
`pastenRowC` on `gridS`. -/
def fullBinomSet (m q : ℕ) (β : Fin m → ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  Finset.range (2 * paramK m q + 5) ×ˢ
    ((multiIndicesLe m (paramK m q)).filter fun ν => ∀ i : Fin m, β i ≤ ν i)

/-- High-weight tail `{p ∈ fullBinomSet m q β : D ≤ q * p.1 + |p.2|}` remaining after row reduction
against `AIndex m q`. -/
def tailBinomSet (m q : ℕ) (β : Fin m → ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  (fullBinomSet m q β).filter fun p => paramD m q ≤ q * p.1 + ∑ i : Fin m, p.2 i

lemma mem_AIndex_and_le_iff_mem_full_not_tail {m q : ℕ} (hq : 1 ≤ q)
    (β : Fin m → ℕ) (p : ℕ × (Fin m → ℕ)) :
    (p ∈ AIndex m q ∧ ∀ i : Fin m, β i ≤ p.2 i) ↔
      (p ∈ fullBinomSet m q β ∧ p ∉ tailBinomSet m q β) := by
  have hD_le_K : paramD m q ≤ paramK m q := by
    dsimp only [paramD, paramK]
    nlinarith
  simp only [fullBinomSet, tailBinomSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    mem_multiIndicesLe, mem_AIndex_iff hq]
  constructor
  · rintro ⟨hwt, hle⟩
    have hp1 : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq
    have h1 : p.1 < 2 * paramK m q + 5 := by omega
    have h2 : ∑ i : Fin m, p.2 i ≤ paramK m q := by omega
    exact ⟨⟨h1, h2, hle⟩, fun h => by omega⟩
  · rintro ⟨hfull, hnot⟩
    have hlt : q * p.1 + ∑ i : Fin m, p.2 i < paramD m q := by
      by_contra hge
      exact hnot ⟨hfull, not_lt.mp hge⟩
    exact ⟨hlt, hfull.2.2⟩

lemma card_tailBinomSet_le {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (β : Fin m → ℕ) :
    (tailBinomSet m q β).card ≤ 2 ^ (3 * paramK m q + 4) := by
  set K0 := paramK m q
  have hK_ge : m + 2 ≤ K0 := by
    dsimp only [K0, paramK]
    nlinarith
  have hsub1 : tailBinomSet m q β ⊆
      Finset.range (2 * K0 + 5) ×ˢ multiIndicesLe m K0 := by
    intro p hp
    simp only [tailBinomSet, fullBinomSet, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1, hp.1.2.1⟩
  have hrange_le : 2 * K0 + 5 ≤ 2 ^ (K0 + 3) := by
    have hK8 : 8 ≤ K0 := by dsimp only [K0, paramK]; nlinarith
    have h1 : 3 * K0 < 3 * 2 ^ K0 :=
      Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
    have h2 : 3 * 2 ^ K0 ≤ 2 ^ 3 * 2 ^ K0 :=
      Nat.mul_le_mul_right _ (by decide)
    have h3 : 2 ^ 3 * 2 ^ K0 = 2 ^ (K0 + 3) := by
      rw [← pow_add, add_comm]
    have h4 : 2 * K0 + 5 ≤ 3 * K0 := by omega
    exact (h4.trans h1.le).trans (h3 ▸ h2)
  calc
    (tailBinomSet m q β).card
      ≤ (Finset.range (2 * K0 + 5) ×ˢ multiIndicesLe m K0).card :=
        Finset.card_le_card hsub1
    _ = (2 * K0 + 5) * (multiIndicesLe m K0).card := by
        rw [Finset.card_product, Finset.card_range]
    _ ≤ 2 ^ (K0 + 3) * 2 ^ (K0 + m + 1) :=
        Nat.mul_le_mul hrange_le card_multiIndicesLe_le
    _ = 2 ^ ((K0 + 3) + (K0 + m + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (3 * K0 + 4) :=
        Nat.pow_le_pow_right (by decide) (by omega)

private lemma prod_univ_sum_piFinset {m : ℕ} {R : Type*} [CommSemiring R]
    (t : Fin m → Finset ℕ) (g : Fin m → ℕ → R) :
    (∏ i : Fin m, ∑ k ∈ t i, g i k) =
      ∑ ν ∈ Fintype.piFinset t, ∏ i : Fin m, g i (ν i) := by
  classical
  simp only [Fintype.piFinset, Finset.prod_sum]
  refine Finset.sum_bij'
    (fun f _ i => f i (Finset.mem_univ i))
    (fun ν _ i _ => ν i)
    (fun f hf => ?_)
    (fun ν hν => ?_)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun f _ => ?_)
  · simp only [Finset.mem_map, Finset.mem_pi] at hf ⊢
    exact ⟨f, fun i _ => hf i (Finset.mem_univ i), rfl⟩
  · simp only [Finset.mem_map, Finset.mem_pi] at hν ⊢
    rcases hν with ⟨f, hf, rfl⟩
    intro i _
    exact hf i (Finset.mem_univ i)
  · rw [Finset.prod_attach Finset.univ (fun i => g i (f i (Finset.mem_univ i)))]

private lemma one_coord_binom_sum {R : Type*} [CommRing R] (f_val : R)
    {y_i β_i K0 : ℕ} (hy : y_i ≤ K0) (hβ : β_i ≤ y_i) :
    (Nat.choose y_i β_i : R) * f_val ^ (y_i - β_i) =
      ∑ k ∈ (Finset.range (K0 + 1)).filter (fun k => β_i ≤ k),
        (Nat.choose y_i k : R) * (Nat.choose k β_i : R) * (f_val - 1) ^ (k - β_i) := by
  have hf_add : f_val ^ (y_i - β_i) = ((f_val - 1) + 1) ^ (y_i - β_i) := by ring
  rw [hf_add, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.mul_sum]
  -- Bijection d ∈ range (y_i - β_i + 1) ↔ k = β_i + d ∈ {k ≤ y_i | β_i ≤ k}
  let S_y := (Finset.range (y_i + 1)).filter fun k => β_i ≤ k
  let S_K := (Finset.range (K0 + 1)).filter fun k => β_i ≤ k
  have hsub : S_y ⊆ S_K := by
    intro k hk
    simp only [S_y, S_K, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have htrim :
      ∑ k ∈ S_K, (Nat.choose y_i k : R) * (Nat.choose k β_i : R) * (f_val - 1) ^ (k - β_i) =
        ∑ k ∈ S_y, (Nat.choose y_i k : R) * (Nat.choose k β_i : R) * (f_val - 1) ^ (k - β_i) := by
    symm
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    simp only [S_K, S_y, Finset.mem_filter, Finset.mem_range] at hk hnot
    have hgt : y_i < k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp
  rw [htrim]
  refine Finset.sum_bij'
    (fun d _ => β_i + d)
    (fun k _ => k - β_i)
    (fun d hd => ?_)
    (fun k hk => ?_)
    (fun d _ => by omega)
    (fun k hk => ?_)
    (fun d _ => ?_)
  · simp only [Finset.mem_range] at hd
    simp only [S_y, Finset.mem_filter, Finset.mem_range]
    omega
  · simp only [S_y, Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_range]
    omega
  · simp only [S_y, Finset.mem_filter] at hk
    omega
  · have hmul_nat : y_i.choose (β_i + d) * (β_i + d).choose β_i =
        y_i.choose β_i * (y_i - β_i).choose d := by
      have h := Nat.choose_mul (n := y_i) (k := β_i + d) (s := β_i) (by omega)
      simpa only [Nat.add_sub_cancel_left] using h
    have hmul_R : (Nat.choose y_i (β_i + d) : R) * (Nat.choose (β_i + d) β_i : R) =
        (Nat.choose y_i β_i : R) * (Nat.choose (y_i - β_i) d : R) := by
      have h := congrArg (Nat.cast : ℕ → R) hmul_nat
      simpa only [Nat.cast_mul] using h
    simp only [Nat.add_sub_cancel_left]
    rw [hmul_R]
    ring

/-- Exact finite binomial expansion of `pastenRowC` around `z̃ = 1` and `f_i = ρ_i * ϖ_i / ρ_* = 1`
on `gridS m q v`. -/
theorem pastenRowC_eq_binomial_sum {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (z_tilde : K) (ϖ : Fin m → K) {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    (ρ : Fin m → K) (β : Fin m → ℕ) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ gridS m q v) :
    pastenRowC m q z_tilde ϖ ρ_star ρ β s =
      ρ_star ^ (paramK m q - ∑ i : Fin m, β i) * (∏ i : Fin m, ϖ i ^ β i) *
        ∑ p ∈ fullBinomSet m q β,
          pastenRowA m q p s *
            (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
            (z_tilde - 1) ^ p.1 *
            (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β i)) := by
  classical
  by_cases hle : ∀ i : Fin m, β i ≤ s.2 i
  · obtain ⟨hy_le, _, _, hn_le⟩ := gridS_bounds hm hq hv hs
    set K0 := paramK m q
    set ns := shiftedX m q s
    let f : Fin m → K := fun i => ρ i * ϖ i / ρ_star
    -- 1. Rewrite pastenRowC in terms of ρ_*^{K0 - |β|} * ϖ^β * z_tilde^ns * ∏ C(y_i, β_i) f_i^{y_i - β_i}
    have hβ_sum_le : ∑ i : Fin m, β i ≤ ∑ i : Fin m, s.2 i :=
      Finset.sum_le_sum fun i _ => hle i
    have hK_split :
        K0 - ∑ i : Fin m, β i = (K0 - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - β i) := by
      have hsum_sub : ∑ i : Fin m, (s.2 i - β i) + ∑ i : Fin m, β i = ∑ i : Fin m, s.2 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      omega
    have hprefac :
        (∏ i : Fin m, ϖ i ^ s.2 i) * ρ_star ^ (K0 - ∑ i : Fin m, s.2 i) *
            (∏ i : Fin m, ρ i ^ (s.2 i - β i)) =
          ρ_star ^ (K0 - ∑ i : Fin m, β i) * (∏ i : Fin m, ϖ i ^ β i) *
            (∏ i : Fin m, f i ^ (s.2 i - β i)) := by
      rw [hK_split, pow_add, ← Finset.prod_pow_eq_pow_sum]
      have hprod_f :
          (∏ i : Fin m, ρ_star ^ (s.2 i - β i)) *
              ((∏ i : Fin m, ϖ i ^ β i) * (∏ i : Fin m, f i ^ (s.2 i - β i))) =
            (∏ i : Fin m, ϖ i ^ s.2 i) * (∏ i : Fin m, ρ i ^ (s.2 i - β i)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [f]
        have hf_cancel : ρ_star ^ (s.2 i - β i) * (ρ i * ϖ i / ρ_star) ^ (s.2 i - β i) =
            (ρ i * ϖ i) ^ (s.2 i - β i) := by
          rw [← mul_pow, mul_div_cancel₀ _ hρ_star]
        have hϖ_split : ϖ i ^ β i * ϖ i ^ (s.2 i - β i) = ϖ i ^ s.2 i := by
          rw [← pow_add, Nat.add_sub_of_le (hle i)]
        calc
          ρ_star ^ (s.2 i - β i) * (ϖ i ^ β i * (ρ i * ϖ i / ρ_star) ^ (s.2 i - β i))
            = ϖ i ^ β i * (ρ_star ^ (s.2 i - β i) * (ρ i * ϖ i / ρ_star) ^ (s.2 i - β i)) := by ring
          _ = ϖ i ^ β i * (ρ i * ϖ i) ^ (s.2 i - β i) := by rw [hf_cancel]
          _ = (ϖ i ^ β i * ϖ i ^ (s.2 i - β i)) * ρ i ^ (s.2 i - β i) := by rw [mul_pow]; ring
          _ = ϖ i ^ s.2 i * ρ i ^ (s.2 i - β i) := by rw [hϖ_split]
      calc
        (∏ i, ϖ i ^ s.2 i) * ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))
          = ρ_star ^ (K0 - ∑ i, s.2 i) * ((∏ i, ϖ i ^ s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))) := by ring
        _ = ρ_star ^ (K0 - ∑ i, s.2 i) *
              ((∏ i, ρ_star ^ (s.2 i - β i)) * ((∏ i, ϖ i ^ β i) * (∏ i, f i ^ (s.2 i - β i)))) := by
            rw [hprod_f]
        _ = ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ_star ^ (s.2 i - β i)) *
              (∏ i, ϖ i ^ β i) * (∏ i, f i ^ (s.2 i - β i)) := by ring
    -- 2. Expand z_tilde^ns
    have hz_exp :
        z_tilde ^ ns =
          ∑ r ∈ Finset.range (2 * K0 + 5), (Nat.choose ns r : K) * (z_tilde - 1) ^ r := by
      have hz1 : z_tilde ^ ns = ((z_tilde - 1) + 1) ^ ns := by ring
      rw [hz1, add_pow]
      simp only [one_pow, mul_one]
      have hsub : Finset.range (ns + 1) ⊆ Finset.range (2 * K0 + 5) :=
        Finset.range_mono (by omega)
      symm
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r _ => by ring
      · intro r _ hnot
        have hgt : ns < r := by
          simp only [Finset.mem_range, not_lt] at hnot
          omega
        rw [Nat.choose_eq_zero_of_lt hgt]
        simp
    -- 3. Expand ∏_i (C(y_i, β_i) * f_i^{y_i - β_i}) and filter to multiIndicesLe m K0
    let t_box : Fin m → Finset ℕ := fun i => (Finset.range (K0 + 1)).filter fun k => β i ≤ k
    have hy_exp :
        (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) * (∏ i : Fin m, f i ^ (s.2 i - β i)) =
          ∑ ν ∈ (multiIndicesLe m K0).filter (fun ν => ∀ i : Fin m, β i ≤ ν i),
            (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K)) *
              (∏ i : Fin m, (Nat.choose (ν i) (β i) : K)) *
              (∏ i : Fin m, (f i - 1) ^ (ν i - β i)) := by
      rw [← Finset.prod_mul_distrib]
      have hcoord :
          (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K) * f i ^ (s.2 i - β i)) =
            ∏ i : Fin m, ∑ k ∈ t_box i,
              (Nat.choose (s.2 i) k : K) * (Nat.choose k (β i) : K) * (f i - 1) ^ (k - β i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hyi : s.2 i ≤ K0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy_le
        exact one_coord_binom_sum (f i) hyi (hle i)
      rw [hcoord, prod_univ_sum_piFinset]
      let Nu_filt := (multiIndicesLe m K0).filter fun ν => ∀ i : Fin m, β i ≤ ν i
      have hsub_nu : Nu_filt ⊆ Fintype.piFinset t_box := by
        intro ν hν
        simp only [Nu_filt, Finset.mem_filter, mem_multiIndicesLe] at hν
        simp only [Fintype.mem_piFinset, t_box, Finset.mem_filter, Finset.mem_range]
        intro i
        have hi : ν i ≤ K0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hν.1
        exact ⟨by omega, hν.2 i⟩
      have htrim_nu :
          ∑ ν ∈ Fintype.piFinset t_box,
              (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K) *
                (Nat.choose (ν i) (β i) : K) * (f i - 1) ^ (ν i - β i)) =
            ∑ ν ∈ Nu_filt,
              (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K) *
                (Nat.choose (ν i) (β i) : K) * (f i - 1) ^ (ν i - β i)) := by
        symm
        refine Finset.sum_subset hsub_nu fun ν hν hnot => ?_
        simp only [Fintype.mem_piFinset, t_box, Finset.mem_filter, Finset.mem_range] at hν
        have hnot_le : ¬ ∑ i : Fin m, ν i ≤ K0 := by
          intro hsum
          exact hnot (Finset.mem_filter.mpr ⟨mem_multiIndicesLe.mpr hsum, fun i => (hν i).2⟩)
        have hex_gt : ∃ i : Fin m, s.2 i < ν i := by
          by_contra hall_le
          push Not at hall_le
          have : ∑ i : Fin m, ν i ≤ ∑ i : Fin m, s.2 i :=
            Finset.sum_le_sum fun i _ => hall_le i
          omega
        obtain ⟨i₀, hi₀⟩ := hex_gt
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [htrim_nu]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    -- 4. Assemble product of r-sum and ν-sum over fullBinomSet
    have hprod_sums :
        z_tilde ^ ns *
            ((∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) * (∏ i : Fin m, f i ^ (s.2 i - β i))) =
          ∑ p ∈ fullBinomSet m q β,
            pastenRowA m q p s *
              (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
              (z_tilde - 1) ^ p.1 *
              (∏ i : Fin m, (f i - 1) ^ (p.2 i - β i)) := by
      rw [hz_exp, hy_exp]
      dsimp only [fullBinomSet, K0]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [pastenRowA, ns]
      ring
    calc
      pastenRowC m q z_tilde ϖ ρ_star ρ β s
        = z_tilde ^ ns * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
            ((∏ i, ϖ i ^ s.2 i) * ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))) := by
          dsimp only [pastenRowC, K0, ns]; ring
      _ = ρ_star ^ (K0 - ∑ i, β i) * (∏ i, ϖ i ^ β i) *
            (z_tilde ^ ns * ((∏ i, (Nat.choose (s.2 i) (β i) : K)) * (∏ i, f i ^ (s.2 i - β i)))) := by
          rw [hprefac]; ring
      _ = ρ_star ^ (K0 - ∑ i, β i) * (∏ i, ϖ i ^ β i) *
            ∑ p ∈ fullBinomSet m q β,
              pastenRowA m q p s *
                (∏ i, (Nat.choose (p.2 i) (β i) : K)) *
                (z_tilde - 1) ^ p.1 *
                (∏ i, (f i - 1) ^ (p.2 i - β i)) := by
          rw [hprod_sums]
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hlhs : pastenRowC m q z_tilde ϖ ρ_star ρ β s = 0 := by
      dsimp only [pastenRowC]
      have h0 : (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [h0]; ring
    have hrhs :
        ∑ p ∈ fullBinomSet m q β,
            pastenRowA m q p s *
              (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
              (z_tilde - 1) ^ p.1 *
              (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β i)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [fullBinomSet, Finset.mem_product, Finset.mem_filter] at hp
      have hlt : s.2 i₀ < p.2 i₀ := lt_of_lt_of_le hi₀ (hp.2.2 i₀)
      have hA0 : pastenRowA (K := K) m q p s = 0 := by
        dsimp only [pastenRowA]
        have h0 : (∏ i : Fin m, (Nat.choose (s.2 i) (p.2 i) : K)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hlt])
        rw [h0]; ring
      rw [hA0]; ring
    rw [hlhs, hrhs, mul_zero]

open Classical in
/-- Lower-left block `X` used to row-reduce the `C_β` block against the `A_{r, ν}` block. -/
noncomputable def rowReductionBlock {K : Type*} [Field K] (m q : ℕ)
    (z_tilde : K) (ϖ : Fin m → K) (ρ_star : K) (ρ : Fin m → K) :
    Matrix {β // β ∈ CIndex m q} {p // p ∈ AIndex m q} K :=
  Matrix.of fun β p =>
    if ∀ i : Fin m, β.1 i ≤ p.1.2 i then
      -(ρ_star ^ (paramK m q - ∑ i : Fin m, β.1 i) *
          (∏ i : Fin m, ϖ i ^ β.1 i) *
          (∏ i : Fin m, (Nat.choose (p.1.2 i) (β.1 i) : K)) *
          (z_tilde - 1) ^ p.1.1 *
          (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.1.2 i - β.1 i)))
    else 0

/-- Row-reduced square `(N₀ + N₁) × (N₀ + N₁)` submatrix `(fromBlocks 1 0 X 1) * M_sq`. -/
noncomputable def reducedPastenSubmatrix {K : Type*} [Field K] (m q : ℕ) (v : Fin m → ℤ)
    (z_tilde : K) (ϖ : Fin m → K) (ρ_star : K) (ρ : Fin m → K)
    (colSel : PastenRow m q → PastenCol m q v) :
    Matrix (PastenRow m q) (PastenRow m q) K :=
  Matrix.fromBlocks 1 0 (rowReductionBlock m q z_tilde ϖ ρ_star ρ) 1 *
    (pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel

lemma det_reducedPastenSubmatrix_eq {K : Type*} [Field K] (m q : ℕ) (v : Fin m → ℤ)
    (z_tilde : K) (ϖ : Fin m → K) (ρ_star : K) (ρ : Fin m → K)
    (colSel : PastenRow m q → PastenCol m q v) :
    (reducedPastenSubmatrix m q v z_tilde ϖ ρ_star ρ colSel).det =
      ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel).det := by
  dsimp only [reducedPastenSubmatrix]
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    one_mul, one_mul]

lemma reducedPastenSubmatrix_inl {K : Type*} [Field K] (m q : ℕ) (v : Fin m → ℤ)
    (z_tilde : K) (ϖ : Fin m → K) (ρ_star : K) (ρ : Fin m → K)
    (colSel : PastenRow m q → PastenCol m q v)
    (p : {p // p ∈ AIndex m q}) (j : PastenRow m q) :
    reducedPastenSubmatrix m q v z_tilde ϖ ρ_star ρ colSel (Sum.inl p) j =
      pastenRowA m q p.1 (colSel j).1 := by
  dsimp only [reducedPastenSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 :
      ∑ x : {β // β ∈ CIndex m q},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (rowReductionBlock m q z_tilde ϖ ρ_star ρ)
            (1 : Matrix {β // β ∈ CIndex m q} {β // β ∈ CIndex m q} K) (Sum.inl p) (Sum.inr x) *
          ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel (Sum.inr x) j) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h2, add_zero]
  have h1 :
      ∑ x : {p // p ∈ AIndex m q},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (rowReductionBlock m q z_tilde ϖ ρ_star ρ)
            (1 : Matrix {β // β ∈ CIndex m q} {β // β ∈ CIndex m q} K) (Sum.inl p) (Sum.inl x) *
          ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel (Sum.inl x) j) =
        pastenRowA m q p.1 (colSel j).1 := by
    simp [Matrix.one_apply, pastenMatrix]
  exact h1

lemma reducedPastenSubmatrix_inr {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (z_tilde : K) (ϖ : Fin m → K) {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    (ρ : Fin m → K) (colSel : PastenRow m q → PastenCol m q v)
    (β : {β // β ∈ CIndex m q}) (j : PastenRow m q) :
    reducedPastenSubmatrix m q v z_tilde ϖ ρ_star ρ colSel (Sum.inr β) j =
      ρ_star ^ (paramK m q - ∑ i : Fin m, β.1 i) * (∏ i : Fin m, ϖ i ^ β.1 i) *
        ∑ p ∈ tailBinomSet m q β.1,
          pastenRowA m q p (colSel j).1 *
            (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
            (z_tilde - 1) ^ p.1 *
            (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i)) := by
  classical
  dsimp only [reducedPastenSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  set s := (colSel j).1
  have hs : s ∈ gridS m q v := (colSel j).2
  have hright :
      ∑ x : {β // β ∈ CIndex m q},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (rowReductionBlock m q z_tilde ϖ ρ_star ρ)
            (1 : Matrix {β // β ∈ CIndex m q} {β // β ∈ CIndex m q} K) (Sum.inr β) (Sum.inr x) *
          ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel (Sum.inr x) j) =
        pastenRowC m q z_tilde ϖ ρ_star ρ β.1 s := by
    simp [Matrix.one_apply, pastenMatrix, s]
  let term : (ℕ × (Fin m → ℕ)) → K := fun p =>
    pastenRowA m q p s *
      (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
      (z_tilde - 1) ^ p.1 *
      (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))
  let pre : K := ρ_star ^ (paramK m q - ∑ i : Fin m, β.1 i) * (∏ i : Fin m, ϖ i ^ β.1 i)
  have hleft :
      ∑ x : {p // p ∈ AIndex m q},
          Matrix.fromBlocks (1 : Matrix {p // p ∈ AIndex m q} {p // p ∈ AIndex m q} K) 0
            (rowReductionBlock m q z_tilde ϖ ρ_star ρ)
            (1 : Matrix {β // β ∈ CIndex m q} {β // β ∈ CIndex m q} K) (Sum.inr β) (Sum.inl x) *
          ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel (Sum.inl x) j) =
        -(pre * ∑ p ∈ (AIndex m q).filter (fun p => ∀ i : Fin m, β.1 i ≤ p.2 i), term p) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter, ← Finset.sum_attach (AIndex m q)]
    change ∑ x ∈ (AIndex m q).attach, _ = _
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.fromBlocks_apply₂₁, rowReductionBlock, Matrix.of_apply, pastenMatrix,
      Matrix.submatrix_apply, id_eq]
    split_ifs with hle
    · dsimp only [pre, term, s]; ring
    · ring
  rw [hleft, hright, pastenRowC_eq_binomial_sum hm hq hv z_tilde ϖ hρ_star ρ β.1 hs]
  change -(pre * ∑ p ∈ (AIndex m q).filter (fun p => ∀ i : Fin m, β.1 i ≤ p.2 i), term p) +
      pre * ∑ p ∈ fullBinomSet m q β.1, term p =
    pre * ∑ p ∈ tailBinomSet m q β.1, term p
  have hpart :
      (AIndex m q).filter (fun p => ∀ i : Fin m, β.1 i ≤ p.2 i) =
        fullBinomSet m q β.1 \ tailBinomSet m q β.1 := by
    ext p
    rw [Finset.mem_filter, Finset.mem_sdiff,
      mem_AIndex_and_le_iff_mem_full_not_tail (by omega : 1 ≤ q) β.1 p]
  have hsub_tail : tailBinomSet m q β.1 ⊆ fullBinomSet m q β.1 := Finset.filter_subset _ _
  have hsum_split :
      ∑ p ∈ fullBinomSet m q β.1, term p =
        (∑ p ∈ fullBinomSet m q β.1 \ tailBinomSet m q β.1, term p) +
          ∑ p ∈ tailBinomSet m q β.1, term p :=
    (Finset.sum_sdiff hsub_tail).symm
  rw [hpart, hsum_split]
  ring

/-! ## Section 2: Ultrametric and Archimedean Leibniz Determinant Bounds -/

lemma abv_sign_int_cast {K : Type*} [Ring K] [Nontrivial K]
    (v : AbsoluteValue K ℝ) (ε : ℤˣ) :
    v ((ε : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp

/-- Ultrametric Leibniz determinant bound: if `v` is non-archimedean and row `r` of `M` is bounded
by `B r ≥ 0`, then `v M.det ≤ ∏ r, B r`. -/
lemma abv_det_le_prod_of_isNonarchimedean {R K : Type*} [Fintype R] [DecidableEq R]
    [CommRing K] [Nontrivial K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (M : Matrix R R K) {B : R → ℝ} (hB_nn : ∀ r : R, 0 ≤ B r)
    (hM : ∀ r c : R, v (M r c) ≤ B r) :
    v M.det ≤ ∏ r : R, B r := by
  rw [Matrix.det_apply']
  have hprod_nn : 0 ≤ ∏ r : R, B r := Finset.prod_nonneg fun r _ => hB_nn r
  have h_sum : ∀ (S : Finset (Equiv.Perm R)),
      (∀ σ ∈ S, v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : R, M (σ i) i) ≤ ∏ r : R, B r) →
      v (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : R, M (σ i) i) ≤ ∏ r : R, B r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simpa using hprod_nn
    | @insert σ S hnot ih =>
      intro hS
      rw [Finset.sum_insert hnot]
      refine (hv _ _).trans (max_le (hS σ (Finset.mem_insert_self σ S)) ?_)
      exact ih fun τ hτ => hS τ (Finset.mem_insert_of_mem hτ)
  refine h_sum Finset.univ fun σ _ => ?_
  rw [map_mul, abv_sign_int_cast v (Equiv.Perm.sign σ), one_mul, map_prod]
  calc
    ∏ i : R, v (M (σ i) i)
      ≤ ∏ i : R, B (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hM (σ i) i)
    _ = ∏ r : R, B r := Equiv.prod_comp σ B

/-- Archimedean Leibniz determinant bound: for any absolute value `w`, if row `r` of `M` is bounded
by `B r ≥ 0`, then `w M.det ≤ |R|^|R| * ∏ r, B r` (via `|R|! ≤ |R|^|R|`). -/
lemma abv_det_le_card_pow_mul_prod {R K : Type*} [Fintype R] [DecidableEq R]
    [CommRing K] [Nontrivial K] (w : AbsoluteValue K ℝ)
    (M : Matrix R R K) {B : R → ℝ} (hB_nn : ∀ r : R, 0 ≤ B r)
    (hM : ∀ r c : R, w (M r c) ≤ B r) :
    w M.det ≤ (Fintype.card R : ℝ) ^ Fintype.card R * ∏ r : R, B r := by
  rw [Matrix.det_apply']
  have hprod_nn : 0 ≤ ∏ r : R, B r := Finset.prod_nonneg fun r _ => hB_nn r
  have hterm : ∀ σ : Equiv.Perm R,
      w (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : R, M (σ i) i) ≤ ∏ r : R, B r := by
    intro σ
    rw [map_mul, abv_sign_int_cast w (Equiv.Perm.sign σ), one_mul, map_prod]
    calc
      ∏ i : R, w (M (σ i) i)
        ≤ ∏ i : R, B (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hM (σ i) i)
      _ = ∏ r : R, B r := Equiv.prod_comp σ B
  have hfac : ((Fintype.card (Equiv.Perm R) : ℕ) : ℝ) ≤ (Fintype.card R : ℝ) ^ Fintype.card R := by
    rw [Fintype.card_perm]
    exact_mod_cast Nat.factorial_le_pow (Fintype.card R)
  calc
    w (∑ σ : Equiv.Perm R, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : R, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm R, w (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : R, M (σ i) i) :=
        w.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm R, ∏ r : R, B r :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((Fintype.card (Equiv.Perm R) : ℕ) : ℝ) * ∏ r : R, B r := by
        simp
    _ ≤ (Fintype.card R : ℝ) ^ Fintype.card R * ∏ r : R, B r :=
        mul_le_mul_of_nonneg_right hfac hprod_nn

lemma nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hk)]
    exact Nat.zero_le _

lemma abv_natCast_le {K : Type*} [CommRing K] [Nontrivial K]
    (w : AbsoluteValue K ℝ) (n : ℕ) : w (n : K) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    refine (w.add_le (k : K) 1).trans ?_
    rw [w.map_one]
    linarith

lemma abv_pastenRowA_le_two_pow {K : Type*} [CommRing K] [Nontrivial K] (w : AbsoluteValue K ℝ)
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (p : ℕ × (Fin m → ℕ)) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ gridS m q v) :
    w (pastenRowA m q p s) ≤ (2 : ℝ) ^ (2 * paramK m q + 4) := by
  have hn_le : shiftedX m q s + ∑ i : Fin m, s.2 i ≤ 2 * paramK m q + 4 :=
    (gridS_bounds hm hq hv hs).2.2.2
  let N_nat : ℕ := (shiftedX m q s).choose p.1 * ∏ i : Fin m, (s.2 i).choose (p.2 i)
  have hcast : pastenRowA (K := K) m q p s = (N_nat : K) := by
    dsimp only [pastenRowA, N_nat]
    push_cast
    rfl
  have hnat_le : N_nat ≤ 2 ^ (2 * paramK m q + 4) := by
    have h1 : (shiftedX m q s).choose p.1 ≤ 2 ^ shiftedX m q s :=
      nat_choose_le_two_pow _ _
    have h2 : (∏ i : Fin m, (s.2 i).choose (p.2 i)) ≤ 2 ^ (∑ i : Fin m, s.2 i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => nat_choose_le_two_pow _ _
    calc
      N_nat ≤ 2 ^ shiftedX m q s * 2 ^ (∑ i : Fin m, s.2 i) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (shiftedX m q s + ∑ i : Fin m, s.2 i) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * paramK m q + 4) := Nat.pow_le_pow_right (by decide) hn_le
  have hw_nat : w (N_nat : K) ≤ (N_nat : ℝ) := abv_natCast_le w N_nat
  rw [hcast]
  exact hw_nat.trans (by exact_mod_cast hnat_le)

/-! ## Section 3: Local Determinant Contraction at Finite and Infinite Places -/

/-- Unshifted evaluation tuple `ψ(x, y) = z̃^x * ∏_i ϖ_i^{y_i}` on `gridS m q v`. -/
noncomputable def pastenPsi {K : Type*} [Field K] (m q : ℕ) (v_vec : Fin m → ℤ)
    (z_tilde : K) (ϖ : Fin m → K) : PastenCol m q v_vec → K :=
  fun s => z_tilde ^ s.1.1 * ∏ i : Fin m, ϖ i ^ s.1.2 i

/-- Shifted evaluation tuple `ψ̃(x, y) = z̃^{n(x)} * ∏_i ϖ_i^{y_i}` with nonnegative exponents. -/
def pastenPsiTilde {K : Type*} [Field K] (m q : ℕ) (v_vec : Fin m → ℤ)
    (z_tilde : K) (ϖ : Fin m → K) : PastenCol m q v_vec → K :=
  fun s => z_tilde ^ shiftedX m q s.1 * ∏ i : Fin m, ϖ i ^ s.1.2 i

lemma pastenPsiTilde_eq_smul {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K) :
    pastenPsiTilde m q v_vec z_tilde ϖ =
      (z_tilde ^ shiftC m q) • pastenPsi m q v_vec z_tilde ϖ := by
  ext s
  dsimp only [pastenPsiTilde, pastenPsi, Pi.smul_apply, smul_eq_mul]
  have htoNat := (gridS_bounds hm hq hv s.2).2.2.1
  have hz_pow : z_tilde ^ shiftedX m q s.1 = z_tilde ^ shiftC m q * z_tilde ^ s.1.1 := by
    rw [← zpow_natCast z_tilde (shiftedX m q s.1), htoNat, zpow_add₀ hz0, zpow_natCast, mul_comm]
  rw [hz_pow, mul_assoc]

lemma pastenPsi_ne_zero {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (z_tilde : K) (ϖ : Fin m → K) :
    pastenPsi m q v_vec z_tilde ϖ ≠ 0 := by
  let s0 : PastenCol m q v_vec := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
  intro h0
  have hs0 : pastenPsi m q v_vec z_tilde ϖ s0 = 0 := congr_fun h0 s0
  simp [pastenPsi, s0] at hs0

lemma pastenPsiTilde_ne_zero {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K) :
    pastenPsiTilde m q v_vec z_tilde ϖ ≠ 0 := by
  rw [pastenPsiTilde_eq_smul hm hq hv hz0 ϖ]
  let s0 : PastenCol m q v_vec := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
  intro h0
  have hs0 : ((z_tilde ^ shiftC m q) • pastenPsi m q v_vec z_tilde ϖ) s0 = 0 := congr_fun h0 s0
  dsimp only [Pi.smul_apply, smul_eq_mul, pastenPsi, s0] at hs0
  simp only [zpow_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hs0
  exact pow_ne_zero (shiftC m q) hz0 hs0

lemma mulHeight_pastenPsiTilde_eq {K : Type*} [Field K] [NumberField K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K) :
    Height.mulHeight (pastenPsiTilde m q v_vec z_tilde ϖ) =
      Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ) := by
  rw [pastenPsiTilde_eq_smul hm hq hv hz0 ϖ]
  exact Height.mulHeight_smul_eq_mulHeight _ (pow_ne_zero _ hz0)

lemma logHeight_pastenPsiTilde_eq {K : Type*} [Field K] [NumberField K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K) :
    Height.logHeight (pastenPsiTilde m q v_vec z_tilde ϖ) =
      Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) := by
  rw [pastenPsiTilde_eq_smul hm hq hv hz0 ϖ]
  exact Height.logHeight_smul_eq_logHeight _ (pow_ne_zero _ hz0)

lemma iSup_abv_pastenPsiTilde_pos {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {v_vec : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K) :
    0 < ⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s) := by
  let s0 : PastenCol m q v_vec := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
  have hpos : 0 < w (pastenPsiTilde m q v_vec z_tilde ϖ s0) := by
    rw [w.pos_iff]
    dsimp only [pastenPsiTilde, s0]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    exact pow_ne_zero _ hz0
  exact hpos.trans_le (Finite.le_ciSup_of_le s0 le_rfl)

/-- General non-archimedean determinant bound valid at every finite place `v` of `K` whenever
`v ρ_star ≤ 1` and `∀ i, v (ρ i) ≤ 1`. -/
lemma finitePlace_det_le_outside {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K)
    {ρ_star : K} (hv_ρs : v ρ_star ≤ 1)
    {ρ : Fin m → K} (hv_ρ : ∀ i : Fin m, v (ρ i) ≤ 1)
    (colSel : PastenRow m q → PastenCol m q v_vec) :
    v (((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel).det) ≤
      (⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^
        (CIndex m q).card := by
  have hv_na : IsNonarchimedean v.val := fun x y => NumberField.FinitePlace.add_le v x y
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hv_na _ _).trans (max_le ih (by simp))
  set Ψ_v : ℝ := ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)
  have hΨ_nn : 0 ≤ Ψ_v := (iSup_abv_pastenPsiTilde_pos v.val hm hq hv hz0 ϖ).le
  let B : PastenRow m q → ℝ := fun r =>
    match r with
    | Sum.inl _ => 1
    | Sum.inr _ => Ψ_v
  have hdet := abv_det_le_prod_of_isNonarchimedean hv_na
    ((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel)
    (B := B)
    (fun r => by cases r <;> [ positivity ; exact hΨ_nn ])
    (fun r c => ?_)
  · have hprod : (∏ r : PastenRow m q, B r) = Ψ_v ^ (CIndex m q).card := by
      rw [Fintype.prod_sum_type]
      simp [B]
    simpa only [NumberField.FinitePlace.coe_apply, hprod] using hdet
  · cases r with
    | inl p =>
      dsimp only [B, Matrix.submatrix_apply, id_eq, pastenMatrix, Matrix.of_apply, pastenRowA]
      change v ((Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
        ∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) ≤ 1
      have hcast :
          (Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
              (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) =
            (((Nat.choose (shiftedX m q (colSel c).1) p.1.1 *
              ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.1.2 i) : ℕ)) : K) := by
        push_cast; rfl
      rw [hcast]
      exact hv_nat _
    | inr β =>
      dsimp only [B, Matrix.submatrix_apply, id_eq, pastenMatrix, Matrix.of_apply, pastenRowC]
      change v (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c) *
        (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (β.1 i) : K)) *
        ρ_star ^ (paramK m q - ∑ i : Fin m, (colSel c).1.2 i) *
        (∏ i : Fin m, ρ i ^ ((colSel c).1.2 i - β.1 i))) ≤ Ψ_v
      rw [map_mul, map_mul, map_mul]
      have h1 : v (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c)) ≤ Ψ_v :=
        Finite.le_ciSup_of_le (colSel c) le_rfl
      have h2 : v (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (β.1 i) : K)) ≤ 1 := by
        have hcast :
            (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (β.1 i) : K)) =
              (((∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (β.1 i) : ℕ)) : K) := by
          push_cast; rfl
        rw [hcast]
        exact hv_nat _
      have h3 : v (ρ_star ^ (paramK m q - ∑ i : Fin m, (colSel c).1.2 i)) ≤ 1 := by
        rw [map_pow]
        exact pow_le_one₀ (apply_nonneg v _) hv_ρs
      have h4 : v (∏ i : Fin m, ρ i ^ ((colSel c).1.2 i - β.1 i)) ≤ 1 := by
        rw [map_prod]
        refine Finset.prod_le_one₀ (fun i _ => apply_nonneg v _) fun i _ => ?_
        rw [map_pow]
        exact pow_le_one₀ (apply_nonneg v _) (hv_ρ i)
      calc
        v (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c)) *
            v (∏ i, (Nat.choose ((colSel c).1.2 i) (β.1 i) : K)) *
            v (ρ_star ^ (paramK m q - ∑ i, (colSel c).1.2 i)) *
            v (∏ i, ρ i ^ ((colSel c).1.2 i - β.1 i))
          ≤ Ψ_v * 1 * 1 * 1 := by gcongr
        _ = Ψ_v := by ring

lemma finitePlace_iSup_pastenPsiTilde_eq_one {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hv_z : v z_tilde = 1)
    {ϖ : Fin m → K} (hv_ϖ : ∀ i : Fin m, v (ϖ i) = 1) :
    (⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) = 1 := by
  let s0 : PastenCol m q v_vec := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
  have : Nonempty (PastenCol m q v_vec) := ⟨s0⟩
  have hconst : ∀ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s) = 1 := by
    intro s
    dsimp only [pastenPsiTilde]
    rw [map_mul, map_pow, hv_z, one_pow, one_mul, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ i, one_pow]
  simp_rw [hconst, ciSup_const]

/-- Active non-archimedean determinant contraction at `v ∈ S_fin`, valid without any coprimality
requirement on `ρ_star`. -/
lemma finitePlace_det_le_active {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hv_z : v z_tilde = 1)
    {ϖ : Fin m → K} (hv_ϖ : ∀ i : Fin m, v (ϖ i) = 1)
    {ρ_star : K} (hv_ρs : v ρ_star ≤ 1)
    {ρ : Fin m → K} (_hv_ρ : ∀ i : Fin m, v (ρ i) ≤ 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hv_z1 : v (z_tilde - 1) ≤ δ ^ q)
    (hv_f1 : ∀ i : Fin m, v (ρ i * ϖ i - ρ_star) ≤ δ)
    (colSel : PastenRow m q → PastenCol m q v_vec) :
    v (((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel).det) ≤
      δ ^ (∑ β ∈ CIndex m q, (paramD m q - ∑ i : Fin m, β i)) := by
  have hv_na : IsNonarchimedean v.val := fun x y => NumberField.FinitePlace.add_le v x y
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hv_na _ _).trans (max_le ih (by simp))
  let B : PastenRow m q → ℝ := fun r =>
    match r with
    | Sum.inl _ => 1
    | Sum.inr β => δ ^ (paramD m q - ∑ i : Fin m, β.1 i)
  have hB_nn : ∀ r : PastenRow m q, 0 ≤ B r := fun r => by
    cases r <;> positivity
  have hB_prod :
      (∏ r : PastenRow m q, B r) =
        δ ^ (∑ β ∈ CIndex m q, (paramD m q - ∑ i : Fin m, β i)) := by
    rw [Fintype.prod_sum_type]
    dsimp only [B]
    rw [Finset.prod_const_one, one_mul]
    change (∏ x ∈ (CIndex m q).attach, δ ^ (paramD m q - ∑ i : Fin m, x.1 i)) = _
    rw [Finset.prod_attach (CIndex m q) (fun β => δ ^ (paramD m q - ∑ i : Fin m, β i)),
      Finset.prod_pow_eq_pow_sum]
  by_cases hcase : δ ≤ v ρ_star
  · -- Case 1: δ ≤ v ρ_star => use row-reduced submatrix
    have hv_ρs_pos : 0 < v ρ_star := hδ_pos.trans_le hcase
    have hρ_star_ne : ρ_star ≠ 0 := v.pos_iff.mp hv_ρs_pos
    rw [← det_reducedPastenSubmatrix_eq m q v_vec z_tilde ϖ ρ_star ρ colSel, ← hB_prod]
    refine abv_det_le_prod_of_isNonarchimedean hv_na
      (reducedPastenSubmatrix m q v_vec z_tilde ϖ ρ_star ρ colSel) hB_nn fun r c => ?_
    cases r with
    | inl p =>
      rw [reducedPastenSubmatrix_inl]
      dsimp only [B, pastenRowA]
      have hcast :
          (Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
              (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) =
            (((Nat.choose (shiftedX m q (colSel c).1) p.1.1 *
              ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.1.2 i) : ℕ)) : K) := by
        push_cast; rfl
      change v _ ≤ 1
      rw [hcast]
      exact hv_nat _
    | inr β =>
      rw [reducedPastenSubmatrix_inr hm hq hv z_tilde ϖ hρ_star_ne ρ colSel β c]
      dsimp only [B]
      change v _ ≤ δ ^ (paramD m q - ∑ i : Fin m, β.1 i)
      set θ : ℝ := δ / v ρ_star
      have hθ_nn : 0 ≤ θ := div_nonneg hδ_pos.le hv_ρs_pos.le
      have hθ_le1 : θ ≤ 1 := (div_le_one hv_ρs_pos).mpr hcase
      have hz_θ : v (z_tilde - 1) ≤ θ ^ q := by
        have hpow_le : v ρ_star ^ q ≤ 1 := pow_le_one₀ hv_ρs_pos.le hv_ρs
        have hdiv : δ ^ q ≤ θ ^ q := by
          dsimp only [θ]
          rw [div_pow, le_div_iff₀ (pow_pos hv_ρs_pos q)]
          exact mul_le_of_le_one_right (pow_nonneg hδ_pos.le q) hpow_le
        exact hv_z1.trans hdiv
      have hf_θ : ∀ i : Fin m, v (ρ i * ϖ i / ρ_star - 1) ≤ θ := by
        intro i
        have hrew : ρ i * ϖ i / ρ_star - 1 = (ρ i * ϖ i - ρ_star) / ρ_star := by
          rw [sub_div, div_self hρ_star_ne]
        rw [hrew, map_div₀]
        exact div_le_div_of_nonneg_right (hv_f1 i) hv_ρs_pos.le
      have hβ_le_D : ∑ i : Fin m, β.1 i ≤ paramD m q := by
        have := mem_CIndex_iff.mp β.2
        omega
      -- Bound the tail sum via ultrametric triangle inequality
      have htail_le :
          v (∑ p ∈ tailBinomSet m q β.1,
              pastenRowA m q p (colSel c).1 *
                (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                (z_tilde - 1) ^ p.1 *
                (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))) ≤
            θ ^ (paramD m q - ∑ i : Fin m, β.1 i) := by
        have h_ultrametric : ∀ (S : Finset (ℕ × (Fin m → ℕ))),
            (∀ p ∈ S,
              v (pastenRowA m q p (colSel c).1 *
                (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                (z_tilde - 1) ^ p.1 *
                (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))) ≤
              θ ^ (paramD m q - ∑ i : Fin m, β.1 i)) →
            v (∑ p ∈ S,
              pastenRowA m q p (colSel c).1 *
                (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                (z_tilde - 1) ^ p.1 *
                (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))) ≤
              θ ^ (paramD m q - ∑ i : Fin m, β.1 i) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _; simpa using pow_nonneg hθ_nn _
          | @insert p S hnot ihS =>
            intro hS
            rw [Finset.sum_insert hnot]
            exact (hv_na _ _).trans
              (max_le (hS p (Finset.mem_insert_self p S))
                (ihS fun p' hp' => hS p' (Finset.mem_insert_of_mem hp')))
        refine h_ultrametric (tailBinomSet m q β.1) fun p hp => ?_
        simp only [tailBinomSet, fullBinomSet, Finset.mem_filter, Finset.mem_product] at hp
        have hA1 : v (pastenRowA m q p (colSel c).1) ≤ 1 := by
          dsimp only [pastenRowA]
          have hcast :
              (Nat.choose (shiftedX m q (colSel c).1) p.1 : K) *
                  (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.2 i) : K)) =
                (((Nat.choose (shiftedX m q (colSel c).1) p.1 *
                  ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.2 i) : ℕ)) : K) := by
            push_cast; rfl
          rw [hcast]
          exact hv_nat _
        have hC1 : v (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) ≤ 1 := by
          have hcast :
              (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) =
                (((∏ i : Fin m, Nat.choose (p.2 i) (β.1 i) : ℕ)) : K) := by
            push_cast; rfl
          rw [hcast]
          exact hv_nat _
        have hz_p : v ((z_tilde - 1) ^ p.1) ≤ θ ^ (q * p.1) := by
          rw [map_pow, pow_mul]
          exact pow_le_pow_left₀ (apply_nonneg v _) hz_θ p.1
        have hf_p :
            v (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i)) ≤
              θ ^ (∑ i : Fin m, (p.2 i - β.1 i)) := by
          rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg v _) fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg v _) (hf_θ i) _
        have hexp_ge :
            paramD m q - ∑ i : Fin m, β.1 i ≤
              q * p.1 + ∑ i : Fin m, (p.2 i - β.1 i) := by
          have hsum_sub :
              ∑ i : Fin m, (p.2 i - β.1 i) + ∑ i : Fin m, β.1 i = ∑ i : Fin m, p.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hp.1.2.2 i)
          have hwt_ge := hp.2
          omega
        rw [map_mul, map_mul, map_mul]
        calc
          v (pastenRowA m q p (colSel c).1) *
              v (∏ i, (Nat.choose (p.2 i) (β.1 i) : K)) *
              v ((z_tilde - 1) ^ p.1) *
              v (∏ i, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))
            ≤ 1 * 1 * θ ^ (q * p.1) * θ ^ (∑ i, (p.2 i - β.1 i)) := by gcongr
          _ = θ ^ (q * p.1 + ∑ i, (p.2 i - β.1 i)) := by rw [one_mul, one_mul, ← pow_add]
          _ ≤ θ ^ (paramD m q - ∑ i, β.1 i) :=
              pow_le_pow_of_le_one hθ_nn hθ_le1 hexp_ge
      have hϖ_one : v (∏ i : Fin m, ϖ i ^ β.1 i) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ i, one_pow]
      have hK_split :
          paramK m q - ∑ i : Fin m, β.1 i = q + (paramD m q - ∑ i : Fin m, β.1 i) := by
        have hKD : paramK m q = paramD m q + q := by dsimp only [paramK, paramD]; ring
        omega
      rw [map_mul, map_mul, hϖ_one, mul_one, map_pow]
      calc
        v ρ_star ^ (paramK m q - ∑ i, β.1 i) *
            v (∑ p ∈ tailBinomSet m q β.1,
              pastenRowA m q p (colSel c).1 *
                (∏ i, (Nat.choose (p.2 i) (β.1 i) : K)) *
                (z_tilde - 1) ^ p.1 *
                (∏ i, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i)))
          ≤ v ρ_star ^ (paramK m q - ∑ i, β.1 i) * θ ^ (paramD m q - ∑ i, β.1 i) := by gcongr
        _ = v ρ_star ^ q *
              (v ρ_star ^ (paramD m q - ∑ i, β.1 i) *
                (δ / v ρ_star) ^ (paramD m q - ∑ i, β.1 i)) := by
            rw [hK_split, pow_add, mul_assoc]
        _ = v ρ_star ^ q * δ ^ (paramD m q - ∑ i, β.1 i) := by
            rw [← mul_pow, mul_div_cancel₀ _ hv_ρs_pos.ne']
        _ ≤ 1 * δ ^ (paramD m q - ∑ i, β.1 i) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hv_ρs_pos.le hv_ρs) (by positivity)
        _ = δ ^ (paramD m q - ∑ i, β.1 i) := one_mul _
  · -- Case 2: v ρ_star < δ => unreduced submatrix already has ρ_star, ρ_i bounded by δ
    have hv_ρs_δ : v ρ_star ≤ δ := le_of_not_ge hcase
    have hv_ρ_δ : ∀ i : Fin m, v (ρ i) ≤ δ := by
      intro i
      have h1 : v (ρ i) = v (ρ i * ϖ i) := by rw [map_mul, hv_ϖ i, mul_one]
      have h2 : ρ i * ϖ i = (ρ i * ϖ i - ρ_star) + ρ_star := by ring
      rw [h1, h2]
      exact (hv_na _ _).trans (max_le (hv_f1 i) hv_ρs_δ)
    rw [← hB_prod]
    refine abv_det_le_prod_of_isNonarchimedean hv_na
      ((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel) hB_nn fun r c => ?_
    cases r with
    | inl p =>
      dsimp only [B, Matrix.submatrix_apply, id_eq, pastenMatrix, Matrix.of_apply, pastenRowA]
      have hcast :
          (Nat.choose (shiftedX m q (colSel c).1) p.1.1 : K) *
              (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.1.2 i) : K)) =
            (((Nat.choose (shiftedX m q (colSel c).1) p.1.1 *
              ∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (p.1.2 i) : ℕ)) : K) := by
        push_cast; rfl
      change v _ ≤ 1
      rw [hcast]
      exact hv_nat _
    | inr β =>
      dsimp only [B, Matrix.submatrix_apply, id_eq, pastenMatrix, Matrix.of_apply, pastenRowC]
      set s := (colSel c).1
      have hs : s ∈ gridS m q v_vec := (colSel c).2
      change v (z_tilde ^ shiftedX m q s * (∏ i, ϖ i ^ s.2 i) *
        (∏ i, (Nat.choose (s.2 i) (β.1 i) : K)) *
        ρ_star ^ (paramK m q - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β.1 i))) ≤
        δ ^ (paramD m q - ∑ i, β.1 i)
      by_cases hle : ∀ i : Fin m, β.1 i ≤ s.2 i
      · have hy_le : ∑ i : Fin m, s.2 i ≤ paramK m q := (gridS_bounds hm hq hv hs).1
        have hz1_s : v (z_tilde ^ shiftedX m q s) = 1 := by rw [map_pow, hv_z, one_pow]
        have hϖ1_s : v (∏ i : Fin m, ϖ i ^ s.2 i) = 1 := by
          rw [map_prod]
          exact Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ i, one_pow]
        have hch1 : v (∏ i : Fin m, (Nat.choose (s.2 i) (β.1 i) : K)) ≤ 1 := by
          have hcast :
              (∏ i : Fin m, (Nat.choose (s.2 i) (β.1 i) : K)) =
                (((∏ i : Fin m, Nat.choose (s.2 i) (β.1 i) : ℕ)) : K) := by
            push_cast; rfl
          rw [hcast]
          exact hv_nat _
        have hρs_p : v (ρ_star ^ (paramK m q - ∑ i, s.2 i)) ≤ δ ^ (paramK m q - ∑ i, s.2 i) := by
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg v _) hv_ρs_δ _
        have hρ_p :
            v (∏ i : Fin m, ρ i ^ (s.2 i - β.1 i)) ≤
              δ ^ (∑ i : Fin m, (s.2 i - β.1 i)) := by
          rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg v _) fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg v _) (hv_ρ_δ i) _
        have hexp_ge :
            paramD m q - ∑ i : Fin m, β.1 i ≤
              (paramK m q - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - β.1 i) := by
          have hsum_sub :
              ∑ i : Fin m, (s.2 i - β.1 i) + ∑ i : Fin m, β.1 i = ∑ i : Fin m, s.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
          have hKD : paramD m q ≤ paramK m q := by dsimp only [paramD, paramK]; nlinarith
          omega
        rw [map_mul, map_mul, map_mul, map_mul, hz1_s, hϖ1_s, one_mul, one_mul]
        calc
          v (∏ i, (Nat.choose (s.2 i) (β.1 i) : K)) *
              v (ρ_star ^ (paramK m q - ∑ i, s.2 i)) *
              v (∏ i, ρ i ^ (s.2 i - β.1 i))
            ≤ 1 * δ ^ (paramK m q - ∑ i, s.2 i) * δ ^ (∑ i, (s.2 i - β.1 i)) := by gcongr
          _ = δ ^ ((paramK m q - ∑ i, s.2 i) + ∑ i, (s.2 i - β.1 i)) := by
              rw [one_mul, ← pow_add]
          _ ≤ δ ^ (paramD m q - ∑ i, β.1 i) :=
              pow_le_pow_of_le_one hδ_pos.le hδ_le hexp_ge
      · push Not at hle
        obtain ⟨i₀, hi₀⟩ := hle
        have hch0 : (∏ i : Fin m, (Nat.choose (s.2 i) (β.1 i) : K)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [hch0]
        simp only [zero_mul, mul_zero, map_zero]
        positivity

/-- Unified archimedean determinant bound at `w : InfinitePlace K` covering both `g_w = 0` and
`0 < g_w`. -/
lemma infinitePlace_det_le {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K)
    {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    {ρ : Fin m → K}
    {B_arch g_w : ℝ} (hB_one : 1 ≤ B_arch) (hg_nn : 0 ≤ g_w)
    (hw_ρs : w ρ_star ≤ B_arch) (hw_ρ : ∀ i : Fin m, w (ρ i) ≤ B_arch)
    (hactive : 0 < g_w →
      1 / 2 ≤ w z_tilde ∧
      w (z_tilde - 1) ≤ Real.exp (-(q : ℝ) * g_w) ∧
      ∀ i : Fin m, w (ρ i * ϖ i / ρ_star - 1) ≤ Real.exp (-g_w))
    (colSel : PastenRow m q → PastenCol m q v_vec) :
    w (((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel).det) ≤
      (Fintype.card (PastenRow m q) : ℝ) ^ Fintype.card (PastenRow m q) *
        (2 : ℝ) ^
          ((AIndex m q).card * (2 * paramK m q + 4) +
            (CIndex m q).card * (8 * paramK m q + 12)) *
        (⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^
          (CIndex m q).card *
        B_arch ^ (∑ β ∈ CIndex m q, (paramK m q - ∑ i : Fin m, β i)) *
        Real.exp (-g_w * ((∑ β ∈ CIndex m q, (paramD m q - ∑ i : Fin m, β i) : ℕ) : ℝ)) := by
  set K0 := paramK m q
  set D := paramD m q
  set Ψ_w : ℝ := ⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)
  have hΨ_nn : 0 ≤ Ψ_w := (iSup_abv_pastenPsiTilde_pos w.val hm hq hv hz0 ϖ).le
  let B_row : PastenRow m q → ℝ := fun r =>
    match r with
    | Sum.inl _ => (2 : ℝ) ^ (2 * K0 + 4)
    | Sum.inr β =>
        (2 : ℝ) ^ (8 * K0 + 12) * Ψ_w *
          B_arch ^ (K0 - ∑ i : Fin m, β.1 i) *
          Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ))
  have hB_nn : ∀ r : PastenRow m q, 0 ≤ B_row r := fun r => by
    cases r with
    | inl _ => positivity
    | inr _ =>
      dsimp only [B_row]
      positivity
  have hprod_eq :
      (Fintype.card (PastenRow m q) : ℝ) ^ Fintype.card (PastenRow m q) *
          (∏ r : PastenRow m q, B_row r) =
        (Fintype.card (PastenRow m q) : ℝ) ^ Fintype.card (PastenRow m q) *
          (2 : ℝ) ^
            ((AIndex m q).card * (2 * K0 + 4) + (CIndex m q).card * (8 * K0 + 12)) *
          Ψ_w ^ (CIndex m q).card *
          B_arch ^ (∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i)) *
          Real.exp (-g_w * ((∑ β ∈ CIndex m q, (D - ∑ i : Fin m, β i) : ℕ) : ℝ)) := by
    rw [Fintype.prod_sum_type]
    dsimp only [B_row]
    have hA_prod :
        (∏ _x : {p // p ∈ AIndex m q}, (2 : ℝ) ^ (2 * K0 + 4)) =
          (2 : ℝ) ^ ((AIndex m q).card * (2 * K0 + 4)) := by
      simp [pow_mul']
    have hC_prod :
        (∏ β : {β // β ∈ CIndex m q},
            ((2 : ℝ) ^ (8 * K0 + 12) * Ψ_w *
              B_arch ^ (K0 - ∑ i : Fin m, β.1 i) *
              Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)))) =
          (2 : ℝ) ^ ((CIndex m q).card * (8 * K0 + 12)) *
            Ψ_w ^ (CIndex m q).card *
            B_arch ^ (∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i)) *
            Real.exp (-g_w * ((∑ β ∈ CIndex m q, (D - ∑ i : Fin m, β i) : ℕ) : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hc1 :
          (∏ _β : {β // β ∈ CIndex m q}, (2 : ℝ) ^ (8 * K0 + 12)) =
            (2 : ℝ) ^ ((CIndex m q).card * (8 * K0 + 12)) := by
        simp [pow_mul']
      have hc2 :
          (∏ _β : {β // β ∈ CIndex m q}, Ψ_w) = Ψ_w ^ (CIndex m q).card := by
        simp
      have hc3 :
          (∏ β : {β // β ∈ CIndex m q}, B_arch ^ (K0 - ∑ i : Fin m, β.1 i)) =
            B_arch ^ (∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i)) := by
        change (∏ β ∈ (CIndex m q).attach, B_arch ^ (K0 - ∑ i : Fin m, β.1 i)) = _
        rw [Finset.prod_attach (CIndex m q) (fun β => B_arch ^ (K0 - ∑ i : Fin m, β i)),
          Finset.prod_pow_eq_pow_sum]
      have hc4 :
          (∏ β : {β // β ∈ CIndex m q},
              Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ))) =
            Real.exp (-g_w * ((∑ β ∈ CIndex m q, (D - ∑ i : Fin m, β i) : ℕ) : ℝ)) := by
        change (∏ β ∈ (CIndex m q).attach,
          Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ))) = _
        rw [Finset.prod_attach (CIndex m q)
          (fun β => Real.exp (-g_w * ((D - ∑ i : Fin m, β i : ℕ) : ℝ))),
          ← Real.exp_sum, ← Finset.mul_sum]
        push_cast
        rfl
      rw [hc1, hc2, hc3, hc4]
    rw [hA_prod, hC_prod, pow_add]
    ring
  rw [← hprod_eq]
  by_cases hg : 0 < g_w
  · -- Active archimedean place: row-reduced submatrix
    obtain ⟨hw_z_half, hw_z1, hw_f1⟩ := hactive hg
    rw [← det_reducedPastenSubmatrix_eq m q v_vec z_tilde ϖ ρ_star ρ colSel]
    refine abv_det_le_card_pow_mul_prod w.val
      (reducedPastenSubmatrix m q v_vec z_tilde ϖ ρ_star ρ colSel) hB_nn fun r c => ?_
    cases r with
    | inl p =>
      rw [reducedPastenSubmatrix_inl]
      exact abv_pastenRowA_le_two_pow w.val hm hq hv p.1 (colSel c).2
    | inr β =>
      rw [reducedPastenSubmatrix_inr hm hq hv z_tilde ϖ hρ_star ρ colSel β c]
      dsimp only [B_row]
      change w _ ≤ _
      -- 1. Bound w(∏ ϖ_i^{β_i}) using exists_mem_gridV_of_sum_le
      have hβ_le_D : ∑ i : Fin m, β.1 i ≤ D := by
        have := mem_CIndex_iff.mp β.2
        omega
      have hβ_le_K0 : ∑ i : Fin m, β.1 i ≤ K0 := by
        have : D ≤ K0 := by dsimp only [D, K0, paramD, paramK]; nlinarith
        omega
      obtain ⟨x_β, hx_β⟩ := exists_mem_gridV_of_sum_le hm hq hv hβ_le_K0
      let s_β : PastenCol m q v_vec := ⟨(x_β, β.1), Finset.mem_union_left _ hx_β⟩
      have hϖ_β_le : w (∏ i : Fin m, ϖ i ^ β.1 i) ≤ (2 : ℝ) ^ (2 * K0 + 4) * Ψ_w := by
        have hs_β_S : (x_β, β.1) ∈ gridS m q v_vec := s_β.2
        have hns_le : shiftedX m q (x_β, β.1) ≤ 2 * K0 + 4 := by
          have := (gridS_bounds hm hq hv hs_β_S).2.2.2
          omega
        have hψ_eq : w (pastenPsiTilde m q v_vec z_tilde ϖ s_β) =
            w z_tilde ^ shiftedX m q (x_β, β.1) * w (∏ i : Fin m, ϖ i ^ β.1 i) := by
          dsimp only [pastenPsiTilde, s_β]
          rw [map_mul, map_pow]
        have hψ_le : w (pastenPsiTilde m q v_vec z_tilde ϖ s_β) ≤ Ψ_w :=
          Finite.le_ciSup_of_le s_β le_rfl
        have hz_pow_ge : (1 / 2 : ℝ) ^ shiftedX m q (x_β, β.1) ≤
            w z_tilde ^ shiftedX m q (x_β, β.1) :=
          pow_le_pow_left₀ (by norm_num) hw_z_half _
        have h1 : (1 / 2 : ℝ) ^ shiftedX m q (x_β, β.1) * w (∏ i : Fin m, ϖ i ^ β.1 i) ≤ Ψ_w :=
          (mul_le_mul_of_nonneg_right hz_pow_ge (apply_nonneg w _)).trans (hψ_eq ▸ hψ_le)
        have h2 : w (∏ i : Fin m, ϖ i ^ β.1 i) ≤
            (2 : ℝ) ^ shiftedX m q (x_β, β.1) * Ψ_w := by
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ shiftedX m q (x_β, β.1) := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 h2_pos.le
          have hcancel : (2 : ℝ) ^ shiftedX m q (x_β, β.1) *
              (1 / 2 : ℝ) ^ shiftedX m q (x_β, β.1) = 1 := by
            rw [← mul_pow]
            norm_num
          rwa [← mul_assoc, hcancel, one_mul] at hmul
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hΨ_nn)
        exact pow_le_pow_right₀ (by norm_num) hns_le
      -- 2. Bound each summand in tailBinomSet m q β.1
      have hterm_le : ∀ p ∈ tailBinomSet m q β.1,
          w (pastenRowA m q p (colSel c).1 *
              (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
              (z_tilde - 1) ^ p.1 *
              (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))) ≤
            (2 : ℝ) ^ (3 * K0 + 4) * Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) := by
        intro p hp
        simp only [tailBinomSet, fullBinomSet, Finset.mem_filter, Finset.mem_product,
          mem_multiIndicesLe] at hp
        have hA_le : w (pastenRowA m q p (colSel c).1) ≤ (2 : ℝ) ^ (2 * K0 + 4) :=
          abv_pastenRowA_le_two_pow w.val hm hq hv p (colSel c).2
        have hC_le : w (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) ≤ (2 : ℝ) ^ K0 := by
          let M_nat : ℕ := ∏ i : Fin m, (p.2 i).choose (β.1 i)
          have hcast : (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) = (M_nat : K) := by
            dsimp only [M_nat]; push_cast; rfl
          have hM_le : M_nat ≤ 2 ^ K0 := by
            calc
              M_nat ≤ ∏ i : Fin m, 2 ^ (p.2 i) :=
                Finset.prod_le_prod fun i _ => nat_choose_le_two_pow _ _
              _ = 2 ^ (∑ i : Fin m, p.2 i) := by rw [Finset.prod_pow_eq_pow_sum]
              _ ≤ 2 ^ K0 := Nat.pow_le_pow_right (by decide) hp.1.2.1
          have hwM : w (M_nat : K) ≤ (M_nat : ℝ) := abv_natCast_le w.val M_nat
          rw [hcast]
          exact hwM.trans (by exact_mod_cast hM_le)
        have hz_p : w ((z_tilde - 1) ^ p.1) ≤ Real.exp (-g_w * ((q * p.1 : ℕ) : ℝ)) := by
          rw [map_pow]
          refine (pow_le_pow_left₀ (apply_nonneg w _) hw_z1 p.1).trans ?_
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          push_cast
          linarith
        have hf_p :
            w (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i)) ≤
              Real.exp (-g_w * ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ)) := by
          rw [map_prod]
          calc
            ∏ i : Fin m, w ((ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))
              ≤ ∏ i : Fin m, Real.exp (-g_w) ^ (p.2 i - β.1 i) := by
                refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
                rw [map_pow]
                exact pow_le_pow_left₀ (apply_nonneg w _) (hw_f1 i) _
            _ = Real.exp (-g_w) ^ (∑ i : Fin m, (p.2 i - β.1 i)) := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ = Real.exp (-g_w * ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ)) := by
                rw [← Real.exp_nat_mul]
                congr 1
                ring
        have hexp_ge :
            D - ∑ i : Fin m, β.1 i ≤ q * p.1 + ∑ i : Fin m, (p.2 i - β.1 i) := by
          have hsum_sub :
              ∑ i : Fin m, (p.2 i - β.1 i) + ∑ i : Fin m, β.1 i = ∑ i : Fin m, p.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hp.1.2.2 i)
          have hwt_ge := hp.2
          omega
        have hexp_le :
            Real.exp (-g_w * ((q * p.1 : ℕ) : ℝ)) *
                Real.exp (-g_w * ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ)) ≤
              Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hnat_cast :
              ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ) ≤
                ((q * p.1 : ℕ) : ℝ) + ((∑ i : Fin m, (p.2 i - β.1 i) : ℕ) : ℝ) := by
            exact_mod_cast hexp_ge
          nlinarith
        rw [map_mul, map_mul, map_mul]
        calc
          w (pastenRowA m q p (colSel c).1) *
              w (∏ i, (Nat.choose (p.2 i) (β.1 i) : K)) *
              w ((z_tilde - 1) ^ p.1) *
              w (∏ i, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))
            ≤ (2 : ℝ) ^ (2 * K0 + 4) * (2 : ℝ) ^ K0 *
                Real.exp (-g_w * ((q * p.1 : ℕ) : ℝ)) *
                Real.exp (-g_w * ((∑ i, (p.2 i - β.1 i) : ℕ) : ℝ)) := by gcongr
          _ = (2 : ℝ) ^ (3 * K0 + 4) *
                (Real.exp (-g_w * ((q * p.1 : ℕ) : ℝ)) *
                  Real.exp (-g_w * ((∑ i, (p.2 i - β.1 i) : ℕ) : ℝ))) := by
              have h2pow : (2 : ℝ) ^ (2 * K0 + 4) * (2 : ℝ) ^ K0 = (2 : ℝ) ^ (3 * K0 + 4) := by
                rw [← pow_add]; congr 1; omega
              rw [← h2pow]; ring
          _ ≤ (2 : ℝ) ^ (3 * K0 + 4) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hsum_tail_le :
          w (∑ p ∈ tailBinomSet m q β.1,
              pastenRowA m q p (colSel c).1 *
                (∏ i : Fin m, (Nat.choose (p.2 i) (β.1 i) : K)) *
                (z_tilde - 1) ^ p.1 *
                (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β.1 i))) ≤
            (2 : ℝ) ^ (6 * K0 + 8) * Real.exp (-g_w * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) := by
        have hcard : ((tailBinomSet m q β.1).card : ℝ) ≤ (2 : ℝ) ^ (3 * K0 + 4) := by
          exact_mod_cast card_tailBinomSet_le hm hq β.1
        calc
          w (∑ p ∈ tailBinomSet m q β.1, _)
            ≤ ∑ p ∈ tailBinomSet m q β.1, w _ := w.val.sum_le _ _
          _ ≤ ∑ _p ∈ tailBinomSet m q β.1,
                ((2 : ℝ) ^ (3 * K0 + 4) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun p hp => hterm_le p hp
          _ = ((tailBinomSet m q β.1).card : ℝ) *
                ((2 : ℝ) ^ (3 * K0 + 4) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ))) := by
              simp
          _ ≤ (2 : ℝ) ^ (3 * K0 + 4) *
                ((2 : ℝ) ^ (3 * K0 + 4) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (2 : ℝ) ^ (6 * K0 + 8) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ)) := by
              rw [← mul_assoc, ← pow_add]; congr 2; omega
      have hρs_pow : w (ρ_star ^ (K0 - ∑ i : Fin m, β.1 i)) ≤ B_arch ^ (K0 - ∑ i : Fin m, β.1 i) := by
        rw [map_pow]
        exact pow_le_pow_left₀ (apply_nonneg w _) hw_ρs _
      rw [map_mul, map_mul]
      calc
        w (ρ_star ^ (K0 - ∑ i, β.1 i)) * w (∏ i, ϖ i ^ β.1 i) *
            w (∑ p ∈ tailBinomSet m q β.1, _)
          ≤ B_arch ^ (K0 - ∑ i, β.1 i) * ((2 : ℝ) ^ (2 * K0 + 4) * Ψ_w) *
              ((2 : ℝ) ^ (6 * K0 + 8) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ))) := by
            gcongr
        _ = (2 : ℝ) ^ (8 * K0 + 12) * Ψ_w * B_arch ^ (K0 - ∑ i, β.1 i) *
              Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ)) := by
            have h2pow : (2 : ℝ) ^ (2 * K0 + 4) * (2 : ℝ) ^ (6 * K0 + 8) = (2 : ℝ) ^ (8 * K0 + 12) := by
              rw [← pow_add]; congr 1; omega
            calc
              B_arch ^ (K0 - ∑ i, β.1 i) * ((2 : ℝ) ^ (2 * K0 + 4) * Ψ_w) *
                  ((2 : ℝ) ^ (6 * K0 + 8) * Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ)))
                = ((2 : ℝ) ^ (2 * K0 + 4) * (2 : ℝ) ^ (6 * K0 + 8)) * Ψ_w *
                    B_arch ^ (K0 - ∑ i, β.1 i) *
                    Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ)) := by ring
              _ = (2 : ℝ) ^ (8 * K0 + 12) * Ψ_w * B_arch ^ (K0 - ∑ i, β.1 i) *
                    Real.exp (-g_w * ((D - ∑ i, β.1 i : ℕ) : ℝ)) := by rw [h2pow]
  · -- Inactive archimedean place: g_w = 0, use unreduced submatrix
    have hg0 : g_w = 0 := le_antisymm (not_lt.mp hg) hg_nn
    refine abv_det_le_card_pow_mul_prod w.val
      ((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel) hB_nn fun r c => ?_
    cases r with
    | inl p =>
      dsimp only [B_row, Matrix.submatrix_apply, id_eq, pastenMatrix, Matrix.of_apply]
      exact abv_pastenRowA_le_two_pow w.val hm hq hv p.1 (colSel c).2
    | inr β =>
      dsimp only [B_row, Matrix.submatrix_apply, id_eq, pastenMatrix, Matrix.of_apply, pastenRowC]
      rw [hg0]
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      set s := (colSel c).1
      have hs : s ∈ gridS m q v_vec := (colSel c).2
      change w (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c) *
        (∏ i, (Nat.choose (s.2 i) (β.1 i) : K)) *
        ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β.1 i))) ≤
        (2 : ℝ) ^ (8 * K0 + 12) * Ψ_w * B_arch ^ (K0 - ∑ i, β.1 i)
      by_cases hle : ∀ i : Fin m, β.1 i ≤ s.2 i
      · have hy_le : ∑ i : Fin m, s.2 i ≤ K0 := (gridS_bounds hm hq hv hs).1
        have h1 : w (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c)) ≤ Ψ_w :=
          Finite.le_ciSup_of_le (colSel c) le_rfl
        have h2 : w (∏ i : Fin m, (Nat.choose (s.2 i) (β.1 i) : K)) ≤ (2 : ℝ) ^ (8 * K0 + 12) := by
          let M_nat : ℕ := ∏ i : Fin m, (s.2 i).choose (β.1 i)
          have hcast : (∏ i : Fin m, (Nat.choose (s.2 i) (β.1 i) : K)) = (M_nat : K) := by
            dsimp only [M_nat]; push_cast; rfl
          have hM_le : M_nat ≤ 2 ^ (8 * K0 + 12) := by
            calc
              M_nat ≤ ∏ i : Fin m, 2 ^ (s.2 i) :=
                Finset.prod_le_prod fun i _ => nat_choose_le_two_pow _ _
              _ = 2 ^ (∑ i : Fin m, s.2 i) := by rw [Finset.prod_pow_eq_pow_sum]
              _ ≤ 2 ^ (8 * K0 + 12) := Nat.pow_le_pow_right (by decide) (by omega)
          have hwM : w (M_nat : K) ≤ (M_nat : ℝ) := abv_natCast_le w.val M_nat
          rw [hcast]
          exact hwM.trans (by exact_mod_cast hM_le)
        have h3 : w (ρ_star ^ (K0 - ∑ i, s.2 i)) ≤ B_arch ^ (K0 - ∑ i, s.2 i) := by
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg w _) hw_ρs _
        have h4 : w (∏ i : Fin m, ρ i ^ (s.2 i - β.1 i)) ≤
            B_arch ^ (∑ i : Fin m, (s.2 i - β.1 i)) := by
          rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg w _) (hw_ρ i) _
        have hK_eq : (K0 - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - β.1 i) =
            K0 - ∑ i : Fin m, β.1 i := by
          have hsum_sub :
              ∑ i : Fin m, (s.2 i - β.1 i) + ∑ i : Fin m, β.1 i = ∑ i : Fin m, s.2 i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
          omega
        rw [map_mul, map_mul, map_mul]
        calc
          w (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c)) *
              w (∏ i, (Nat.choose (s.2 i) (β.1 i) : K)) *
              w (ρ_star ^ (K0 - ∑ i, s.2 i)) *
              w (∏ i, ρ i ^ (s.2 i - β.1 i))
            ≤ Ψ_w * (2 : ℝ) ^ (8 * K0 + 12) * B_arch ^ (K0 - ∑ i, s.2 i) *
                B_arch ^ (∑ i, (s.2 i - β.1 i)) := by gcongr
          _ = (2 : ℝ) ^ (8 * K0 + 12) * Ψ_w *
                (B_arch ^ (K0 - ∑ i, s.2 i) * B_arch ^ (∑ i, (s.2 i - β.1 i))) := by ring
          _ = (2 : ℝ) ^ (8 * K0 + 12) * Ψ_w * B_arch ^ (K0 - ∑ i, β.1 i) := by
              rw [← pow_add, hK_eq]
      · push Not at hle
        obtain ⟨i₀, hi₀⟩ := hle
        have hch0 : (∏ i : Fin m, (Nat.choose (s.2 i) (β.1 i) : K)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
        rw [hch0]
        simp only [mul_zero, zero_mul, map_zero]
        positivity

/-! ## Section 4: Global Product Formula Assembly — Adelic Lemma H -/

private lemma adelic_comb_rearrangement
    {m q N0 N1 N D K0 sumC sumK : ℕ}
    (hm : 2 ≤ m) (hq2 : 2 ≤ q) (hD_def : D = (m + 1) * q) (hK0_def : K0 = (m + 2) * q)
    (hN_eq : N = N0 + N1) (hN1_pos : 0 < N1)
    (hN_le_pow : N ≤ 2 ^ (3 * D))
    (hN0_le_mul : N0 ≤ (m + 1) * 2 ^ m * N1)
    (hsumK_eq : sumK = sumC + N1 * q)
    (hsumC_nat : N1 * D ≤ 2 * sumC)
    {n_K G_tot B_arch H_psi : ℝ}
    (hn_K_pos : 0 < n_K) (hB_one : 1 ≤ B_arch) (hG_pos : 0 < G_tot - n_K * Real.log B_arch)
    (hmain_log :
      (sumC : ℝ) * G_tot ≤
        n_K * Real.log ((N : ℝ) ^ N * (2 : ℝ) ^ (N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12)) * B_arch ^ sumK) +
          (N1 : ℝ) * H_psi) :
    (G_tot - n_K * Real.log B_arch) / 2 ≤
      H_psi / (D : ℝ) +
        n_K * Real.log B_arch / ((m : ℝ) + 1) +
        30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1_rpos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast hN1_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by rw [hD_def]; exact Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have hlogN_le : Real.log (N : ℝ) ≤ 3 * (D : ℝ) := by
    have hN_cast : (N : ℝ) ≤ (2 : ℝ) ^ (3 * D) := by exact_mod_cast hN_le_pow
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (3 * D)) := Real.log_le_log hN_rpos hN_cast
      _ = ((3 * D : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (3 * D)
      _ ≤ ((3 * D : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le_one (by positivity)
      _ = 3 * (D : ℝ) := by push_cast; ring
  have h_lin_nat :
      3 * D * N + N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12) ≤
        30 * (m + 2) * 2 ^ m * D * N1 := by
    have h1_2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hN_le1 : N ≤ (m + 2) * 2 ^ m * N1 := by
      calc
        N = N0 + N1 := hN_eq
        _ ≤ (m + 1) * 2 ^ m * N1 + 1 * N1 := Nat.add_le_add hN0_le_mul (by omega)
        _ ≤ (m + 1) * 2 ^ m * N1 + 2 ^ m * N1 :=
            Nat.add_le_add_left (Nat.mul_le_mul_right N1 h1_2m) _
        _ = (m + 2) * 2 ^ m * N1 := by ring
    have h2K_le : 2 * K0 + 4 ≤ 6 * D := by
      rw [hK0_def, hD_def]
      have : 4 ≤ q * 2 := by omega
      nlinarith
    have h8K_le : 8 * K0 + 12 ≤ 20 * D := by
      rw [hK0_def, hD_def]
      have : 12 ≤ q * 6 := by omega
      nlinarith
    have ht1 : 3 * D * N ≤ 3 * (m + 2) * 2 ^ m * D * N1 := by
      calc
        3 * D * N ≤ 3 * D * ((m + 2) * 2 ^ m * N1) := Nat.mul_le_mul_left (3 * D) hN_le1
        _ = 3 * (m + 2) * 2 ^ m * D * N1 := by ring
    have ht2 : N0 * (2 * K0 + 4) ≤ 6 * (m + 2) * 2 ^ m * D * N1 := by
      have hm_le : m + 1 ≤ m + 2 := by omega
      calc
        N0 * (2 * K0 + 4) ≤ ((m + 1) * 2 ^ m * N1) * (6 * D) := Nat.mul_le_mul hN0_le_mul h2K_le
        _ ≤ ((m + 2) * 2 ^ m * N1) * (6 * D) :=
            Nat.mul_le_mul_right (6 * D) (Nat.mul_le_mul_right N1 (Nat.mul_le_mul_right (2 ^ m) hm_le))
        _ = 6 * (m + 2) * 2 ^ m * D * N1 := by ring
    have ht3 : N1 * (8 * K0 + 12) ≤ 20 * (m + 2) * 2 ^ m * D * N1 := by
      have hfactor : 1 ≤ (m + 2) * 2 ^ m := Nat.mul_pos (by omega) h1_2m
      calc
        N1 * (8 * K0 + 12) ≤ N1 * (20 * D) := Nat.mul_le_mul_left N1 h8K_le
        _ = 20 * (1 * D * N1) := by ring
        _ ≤ 20 * (((m + 2) * 2 ^ m) * D * N1) :=
            Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right N1 (Nat.mul_le_mul_right D hfactor))
        _ = 20 * (m + 2) * 2 ^ m * D * N1 := by ring
    have hsum29 := Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
    nlinarith
  have hlogC_le :
      Real.log ((N : ℝ) ^ N * (2 : ℝ) ^ (N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12)) * B_arch ^ sumK) ≤
        ((sumC : ℝ) + (N1 : ℝ) * (q : ℝ)) * Real.log B_arch +
          30 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ) := by
    have hB_pos : 0 < B_arch := zero_lt_one.trans_le hB_one
    rw [Real.log_mul (by positivity) (pow_pos hB_pos sumK).ne',
      Real.log_mul (pow_pos hN_rpos N).ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, hsumK_eq]
    have hN_term : (N : ℝ) * Real.log (N : ℝ) ≤ ((3 * D * N : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogN_le hN_rpos.le
      push_cast; linarith
    have h2_term :
        ((N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12) : ℕ) : ℝ) * Real.log 2 ≤
          ((N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12) : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hlog2_le_one
        (Nat.cast_nonneg (N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12)))
    have hlin_real :
        ((3 * D * N : ℕ) : ℝ) + ((N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12) : ℕ) : ℝ) ≤
          30 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ) := by
      have hcast :
          ((3 * D * N + N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12) : ℕ) : ℝ) ≤
            ((30 * (m + 2) * 2 ^ m * D * N1 : ℕ) : ℝ) := by
        exact_mod_cast h_lin_nat
      push_cast at hcast ⊢
      linarith
    have hcast_sumC : ((sumC + N1 * q : ℕ) : ℝ) = (sumC : ℝ) + (N1 : ℝ) * (q : ℝ) := by
      push_cast; ring
    rw [hcast_sumC]
    linarith
  have hsumC_lower : (N1 : ℝ) * (D : ℝ) / 2 ≤ (sumC : ℝ) := by
    have hreal : (N1 : ℝ) * (D : ℝ) ≤ 2 * (sumC : ℝ) := by exact_mod_cast hsumC_nat
    linarith
  have hstep1 :
      ((N1 : ℝ) * (D : ℝ) / 2) * (G_tot - n_K * Real.log B_arch) ≤
        (sumC : ℝ) * (G_tot - n_K * Real.log B_arch) :=
    mul_le_mul_of_nonneg_right hsumC_lower hG_pos.le
  have hstep2 :
      (sumC : ℝ) * (G_tot - n_K * Real.log B_arch) ≤
        (N1 : ℝ) * H_psi +
          n_K * (N1 : ℝ) * (q : ℝ) * Real.log B_arch +
          30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ) := by
    have hmul_nK := mul_le_mul_of_nonneg_left hlogC_le hn_K_pos.le
    have hexpand :
        n_K * (((sumC : ℝ) + (N1 : ℝ) * (q : ℝ)) * Real.log B_arch +
            30 * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ)) =
          (sumC : ℝ) * (n_K * Real.log B_arch) +
            n_K * (N1 : ℝ) * (q : ℝ) * Real.log B_arch +
            30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ) := by ring
    have hsub : (sumC : ℝ) * (G_tot - n_K * Real.log B_arch) =
        (sumC : ℝ) * G_tot - (sumC : ℝ) * (n_K * Real.log B_arch) := by ring
    linarith
  have hN1D_pos : (0 : ℝ) < (N1 : ℝ) * (D : ℝ) := mul_pos hN1_rpos hD_pos
  have hdiv := div_le_div_of_nonneg_right (hstep1.trans hstep2) hN1D_pos.le
  have hlhs_eq :
      (((N1 : ℝ) * (D : ℝ) / 2) * (G_tot - n_K * Real.log B_arch)) / ((N1 : ℝ) * (D : ℝ)) =
        (G_tot - n_K * Real.log B_arch) / 2 := by
    field_simp [hN1D_pos.ne']
  have hq_div_D : (q : ℝ) / (D : ℝ) = 1 / ((m : ℝ) + 1) := by
    have hDr : (D : ℝ) = ((m : ℝ) + 1) * (q : ℝ) := by rw [hD_def]; push_cast; ring
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hDr]
    field_simp [hq_ne, hm1_ne]
  have hrhs_eq :
      ((N1 : ℝ) * H_psi +
          n_K * (N1 : ℝ) * (q : ℝ) * Real.log B_arch +
          30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ)) /
        ((N1 : ℝ) * (D : ℝ)) =
      H_psi / (D : ℝ) +
        n_K * Real.log B_arch / ((m : ℝ) + 1) +
        30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
    have hN1_ne : (N1 : ℝ) ≠ 0 := hN1_rpos.ne'
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have h1 :
        ((N1 : ℝ) * H_psi +
            n_K * (N1 : ℝ) * (q : ℝ) * Real.log B_arch +
            30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m * (D : ℝ) * (N1 : ℝ)) /
          ((N1 : ℝ) * (D : ℝ)) =
        H_psi / (D : ℝ) +
          n_K * Real.log B_arch * ((q : ℝ) / (D : ℝ)) +
          30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
      field_simp [hN1_ne, hD_ne]
    rw [h1, hq_div_D]
    ring
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- **Adelic Height-Determinant Inequality (Number-Field Lemma H)**:
For any number field `K`, prime `q`, parameters `m ≥ 2`, active finite places `S_fin` with radii
`0 < δ_fin v ≤ 1`, and archimedean proximity exponents `g_arch w ≥ 0`, if `z_tilde ∉ {0, 1}`,
`ϖ_i ≠ 0`, and integral shell multipliers `ρ_star, ρ_i ≠ 0` satisfy `w(ρ) ≤ B_arch` at all
`w ∣ ∞`, non-archimedean congruences `v(z_tilde - 1) ≤ (δ_fin v)^q` and
`v(ρ_i * ϖ_i - ρ_star) ≤ δ_fin v` on `S_fin` (where `z_tilde, ϖ_i` are `S_fin`-units), and
archimedean proximity `w(z_tilde - 1) ≤ e^{-q g_w}` and `w(ρ_i * ϖ_i / ρ_star - 1) ≤ e^{-g_w}`
wherever `g_w > 0`, then:
`(G_tot - n_K * log B_arch) / 2 ≤ logHeight ψ / D + n_K * log B_arch / (m + 1) + 30 * n_K * (m + 2) * 2^m`. -/
theorem adelic_height_determinant_bound {K : Type*} [Field K] [NumberField K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v_vec i = (i.val : ℤ) + (m : ℤ) * n_i)
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (hz1 : z_tilde ≠ 1)
    {ϖ : Fin m → K} (hϖ : ∀ i : Fin m, ϖ i ≠ 0)
    {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    {ρ : Fin m → K} (hρ : ∀ i : Fin m, ρ i ≠ 0)
    (hv_int_star : ∀ v : NumberField.FinitePlace K, v ρ_star ≤ 1)
    (hv_int_ρ : ∀ (v : NumberField.FinitePlace K) (i : Fin m), v (ρ i) ≤ 1)
    (S_fin : Finset (NumberField.FinitePlace K)) (δ_fin : NumberField.FinitePlace K → ℝ)
    (hδ_pos : ∀ v ∈ S_fin, 0 < δ_fin v) (hδ_le : ∀ v ∈ S_fin, δ_fin v ≤ 1)
    (hv_unit_z : ∀ v ∈ S_fin, v z_tilde = 1)
    (hv_unit_ϖ : ∀ v ∈ S_fin, ∀ i : Fin m, v (ϖ i) = 1)
    (hv_prox_z : ∀ v ∈ S_fin, v (z_tilde - 1) ≤ (δ_fin v) ^ q)
    (hv_prox_f : ∀ v ∈ S_fin, ∀ i : Fin m, v (ρ i * ϖ i - ρ_star) ≤ δ_fin v)
    {B_arch : ℝ} (hB_one : 1 ≤ B_arch)
    (hw_ρs : ∀ w : NumberField.InfinitePlace K, w ρ_star ≤ B_arch)
    (hw_ρ : ∀ (w : NumberField.InfinitePlace K) (i : Fin m), w (ρ i) ≤ B_arch)
    (g_arch : NumberField.InfinitePlace K → ℝ)
    (hg_nn : ∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w)
    (hw_active : ∀ w : NumberField.InfinitePlace K, 0 < g_arch w →
      1 / 2 ≤ w z_tilde ∧
      w (z_tilde - 1) ≤ Real.exp (-(q : ℝ) * g_arch w) ∧
      ∀ i : Fin m, w (ρ i * ϖ i / ρ_star - 1) ≤ Real.exp (-g_arch w)) :
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    let G_tot : ℝ :=
      (∑ v ∈ S_fin, Real.log ((δ_fin v)⁻¹)) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
    (G_tot - n_K * Real.log B_arch) / 2 ≤
      Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) / (paramD m q : ℝ) +
        n_K * Real.log B_arch / ((m : ℝ) + 1) +
        30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
  classical
  intro n_K G_tot
  -- If G_tot - n_K * log B_arch ≤ 0, LHS ≤ 0 while every term on RHS is ≥ 0!
  have hn_K_pos : 0 < n_K := by
    dsimp only [n_K]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB_one
  have hD_pos_nat : 0 < paramD m q := Nat.mul_pos (by omega) hq.pos
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by exact_mod_cast hD_pos_nat
  by_cases hG_pos : G_tot - n_K * Real.log B_arch ≤ 0
  · have hlhs_nonpos : (G_tot - n_K * Real.log B_arch) / 2 ≤ 0 := by linarith
    have hrhs_nn :
        0 ≤ Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) / (paramD m q : ℝ) +
          n_K * Real.log B_arch / ((m : ℝ) + 1) +
          30 * n_K * ((m : ℝ) + 2) * (2 : ℝ) ^ m := by
      have h1 : 0 ≤ Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) :=
        Height.logHeight_nonneg _
      positivity
    exact hlhs_nonpos.trans hrhs_nn
  push Not at hG_pos
  -- Choose non-singular square minor Δ ≠ 0
  obtain ⟨colSel, _, hΔ_ne⟩ := exists_nonsingular_submatrix_pastenMatrix
    hm hq hv hv_mod hz0 hz1 hϖ hρ_star hρ
  set Δ : K := ((pastenMatrix m q v_vec z_tilde ϖ ρ_star ρ).submatrix id colSel).det
  set N0 : ℕ := (AIndex m q).card
  set N1 : ℕ := (CIndex m q).card
  set N : ℕ := Fintype.card (PastenRow m q)
  set D : ℕ := paramD m q
  set K0 : ℕ := paramK m q
  set sumC : ℕ := ∑ β ∈ CIndex m q, (D - ∑ i : Fin m, β i)
  set sumK : ℕ := ∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i)
  have hN_eq : N = N0 + N1 := by
    dsimp only [N, N0, N1, PastenRow]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hN1_pos : 0 < N1 :=
    Finset.card_pos.mpr ⟨0, zero_mem_CIndex (by omega) hq.pos⟩
  have hN_pos : 0 < N := by omega
  -- 1. Product Formula: (∏ w, w Δ ^ w.mult) * ∏ᶠ v, v Δ = 1
  have hpf := NumberField.prod_abs_eq_one hΔ_ne
  -- 2. Bound the finite-place finprod
  let δ_ext : NumberField.FinitePlace K → ℝ := fun v =>
    if v ∈ S_fin then (δ_fin v) ^ sumC else 1
  let Ψ_fin : NumberField.FinitePlace K → ℝ := fun v =>
    (⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1
  have hδ_ext_supp : δ_ext.HasFiniteMulSupport := by
    refine S_fin.finite_toSet.subset fun v hv_supp => ?_
    rw [Function.mem_mulSupport] at hv_supp
    by_cases hvS : v ∈ S_fin
    · exact hvS
    · simp [δ_ext, hvS] at hv_supp
  have hψT_ne : pastenPsiTilde m q v_vec z_tilde ϖ ≠ 0 :=
    pastenPsiTilde_ne_zero hm hq.two_le hv hz0 ϖ
  have hΨ_base_supp :
      (fun v : NumberField.FinitePlace K =>
        ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)).HasFiniteMulSupport := by
    have : Nonempty (PastenCol m q v_vec) :=
      ⟨⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq.two_le hv)⟩⟩
    refine Function.HasFiniteMulSupport.iSup fun s =>
      NumberField.FinitePlace.hasFiniteMulSupport ?_
    dsimp only [pastenPsiTilde]
    exact mul_ne_zero (pow_ne_zero _ hz0)
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ i))
  have hΨ_fin_supp : Ψ_fin.HasFiniteMulSupport := hΨ_base_supp.pow N1
  have hfin_pt : ∀ v : NumberField.FinitePlace K, v Δ ≤ δ_ext v * Ψ_fin v := by
    intro v
    by_cases hvS : v ∈ S_fin
    · have hΨ1 : Ψ_fin v = 1 := by
        dsimp only [Ψ_fin]
        rw [finitePlace_iSup_pastenPsiTilde_eq_one v hm hq.two_le hv
          (hv_unit_z v hvS) (hv_unit_ϖ v hvS), one_pow]
      simp only [δ_ext, hvS, ↓reduceIte, hΨ1, mul_one]
      exact finitePlace_det_le_active v hm hq.two_le hv
        (hv_unit_z v hvS) (hv_unit_ϖ v hvS) (hv_int_star v) (hv_int_ρ v)
        (hδ_pos v hvS) (hδ_le v hvS) (hv_prox_z v hvS) (hv_prox_f v hvS) colSel
    · simp only [δ_ext, hvS, ↓reduceIte, one_mul]
      exact finitePlace_det_le_outside v hm hq.two_le hv hz0 ϖ
        (hv_int_star v) (hv_int_ρ v) colSel
  have hfin_prod_le :
      (∏ᶠ v : NumberField.FinitePlace K, v Δ) ≤
        (∏ v ∈ S_fin, (δ_fin v) ^ sumC) *
          (∏ᶠ v : NumberField.FinitePlace K,
            ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1 := by
    have h1 :
        (∏ᶠ v : NumberField.FinitePlace K, v Δ) ≤
          ∏ᶠ v : NumberField.FinitePlace K, (δ_ext v * Ψ_fin v) :=
      finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport hΔ_ne)
        (fun v => apply_nonneg v _) (hδ_ext_supp.mul hΨ_fin_supp) hfin_pt
    rw [finprod_mul_distrib hδ_ext_supp hΨ_fin_supp] at h1
    have hδ_eq : (∏ᶠ v : NumberField.FinitePlace K, δ_ext v) = ∏ v ∈ S_fin, (δ_fin v) ^ sumC := by
      rw [finprod_eq_prod_of_mulSupport_subset δ_ext (s := S_fin)]
      · refine Finset.prod_congr rfl fun v hvS => by simp [δ_ext, hvS]
      · intro v hv_supp
        rw [Function.mem_mulSupport] at hv_supp
        by_cases hvS : v ∈ S_fin
        · exact hvS
        · simp [δ_ext, hvS] at hv_supp
    have hΨ_eq :
        (∏ᶠ v : NumberField.FinitePlace K, Ψ_fin v) =
          (∏ᶠ v : NumberField.FinitePlace K,
            ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1 :=
      (finprod_pow hΨ_base_supp N1).symm
    rwa [hδ_eq, hΨ_eq] at h1
  -- 3. Bound the infinite-place product
  set C_comb : ℝ :=
    (N : ℝ) ^ N * (2 : ℝ) ^ (N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12)) * B_arch ^ sumK
  have harch_prod_le :
      (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult) ≤
        C_comb ^ (Module.finrank ℚ K) *
          (∏ w : NumberField.InfinitePlace K,
            (⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
          Real.exp (-((sumC : ℝ) * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) := by
    have hpt : ∀ w : NumberField.InfinitePlace K,
        w Δ ^ w.mult ≤
          C_comb ^ w.mult *
            ((⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
            Real.exp (-((sumC : ℝ) * ((w.mult : ℝ) * g_arch w))) := by
      intro w
      have hw1 := infinitePlace_det_le w hm hq.two_le hv hz0 ϖ hρ_star hB_one (hg_nn w)
        (hw_ρs w) (hw_ρ w) (hw_active w) colSel
      have hpow := pow_le_pow_left₀ (apply_nonneg w _) hw1 w.mult
      have hrw :
          ((N : ℝ) ^ N * (2 : ℝ) ^ (N0 * (2 * K0 + 4) + N1 * (8 * K0 + 12)) *
              (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1 *
              B_arch ^ sumK * Real.exp (-g_arch w * (sumC : ℝ))) ^ w.mult =
            C_comb ^ w.mult *
              ((⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
              Real.exp (-((sumC : ℝ) * ((w.mult : ℝ) * g_arch w))) := by
        dsimp only [C_comb]
        have hΨ_swap :
            ((⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1) ^ w.mult =
              ((⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 := by
          rw [← pow_mul, mul_comm N1 w.mult, pow_mul]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, hΨ_swap]
        have hexp_eq :
            Real.exp ((w.mult : ℝ) * (-g_arch w * (sumC : ℝ))) =
              Real.exp (-((sumC : ℝ) * ((w.mult : ℝ) * g_arch w))) := by
          congr 1; ring
        rw [hexp_eq]
        ring
      exact hpow.trans_eq hrw
    calc
      (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult)
        ≤ ∏ w : NumberField.InfinitePlace K,
            (C_comb ^ w.mult *
              ((⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
              Real.exp (-((sumC : ℝ) * ((w.mult : ℝ) * g_arch w)))) :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => hpt w
      _ = (∏ w : NumberField.InfinitePlace K, C_comb ^ w.mult) *
            (∏ w : NumberField.InfinitePlace K,
              ((⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1) *
            (∏ w : NumberField.InfinitePlace K,
              Real.exp (-((sumC : ℝ) * ((w.mult : ℝ) * g_arch w)))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C_comb ^ (Module.finrank ℚ K) *
            (∏ w : NumberField.InfinitePlace K,
              (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
            Real.exp (-((sumC : ℝ) * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) := by
          rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq,
            Finset.prod_pow, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  -- 4. Combine via Product Formula and NumberField.mulHeight_eq
  have h1_le :
      (1 : ℝ) ≤
        C_comb ^ (Module.finrank ℚ K) *
          (Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ)) ^ N1 *
          (∏ v ∈ S_fin, (δ_fin v) ^ sumC) *
          Real.exp (-((sumC : ℝ) * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) := by
    have hC_nn : 0 ≤ C_comb := by dsimp only [C_comb]; positivity
    have harch_rhs_nn :
        0 ≤ C_comb ^ (Module.finrank ℚ K) *
          (∏ w : NumberField.InfinitePlace K,
            (⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
          Real.exp (-((sumC : ℝ) * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) :=
      mul_nonneg
        (mul_nonneg (pow_nonneg hC_nn _)
          (pow_nonneg (Finset.prod_nonneg fun w _ =>
            pow_nonneg (iSup_abv_pastenPsiTilde_pos w.val hm hq.two_le hv hz0 ϖ).le _) _))
        (Real.exp_pos _).le
    have hmul := mul_le_mul harch_prod_le hfin_prod_le
      (finprod_nonneg fun v => apply_nonneg v _)
      harch_rhs_nn
    rw [hpf] at hmul
    have hH_eq :
        (∏ w : NumberField.InfinitePlace K,
            (⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
          (∏ᶠ v : NumberField.FinitePlace K,
            ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1 =
        (Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ)) ^ N1 := by
      rw [← mul_pow, ← NumberField.mulHeight_eq hψT_ne,
        mulHeight_pastenPsiTilde_eq hm hq.two_le hv hz0 ϖ]
    calc
      (1 : ℝ) ≤ _ := hmul
      _ = C_comb ^ (Module.finrank ℚ K) *
            ((∏ w : NumberField.InfinitePlace K,
                (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ N1 *
              (∏ᶠ v : NumberField.FinitePlace K,
                ⨆ s, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ N1) *
            (∏ v ∈ S_fin, (δ_fin v) ^ sumC) *
            Real.exp (-((sumC : ℝ) * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) := by
          ring
      _ = _ := by rw [hH_eq]
  -- 5. Take Real.log of 1 ≤ RHS
  have hC_comb_pos : 0 < C_comb := by
    dsimp only [C_comb]
    have hN_cast_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    positivity
  have hH_pos : 0 < Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ) :=
    Height.mulHeight_pos _
  have hδ_prod_pos : 0 < ∏ v ∈ S_fin, (δ_fin v) ^ sumC :=
    Finset.prod_pos fun v hvS => pow_pos (hδ_pos v hvS) sumC
  have hlog_ineq := Real.log_nonneg h1_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) hδ_prod_pos.ne',
    Real.log_mul (pow_pos hC_comb_pos _).ne' (pow_pos hH_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_exp, ← Height.logHeight_eq_log_mulHeight] at hlog_ineq
  have hlog_δ :
      Real.log (∏ v ∈ S_fin, (δ_fin v) ^ sumC) =
        -((sumC : ℝ) * ∑ v ∈ S_fin, Real.log ((δ_fin v)⁻¹)) := by
    rw [Real.log_prod fun v hvS => (pow_pos (hδ_pos v hvS) sumC).ne']
    have hcongr :
        ∑ v ∈ S_fin, Real.log ((δ_fin v) ^ sumC) =
          ∑ v ∈ S_fin, -((sumC : ℝ) * Real.log ((δ_fin v)⁻¹)) := by
      refine Finset.sum_congr rfl fun v hvS => ?_
      rw [Real.log_pow, Real.log_inv]
      ring
    rw [hcongr, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hlog_δ] at hlog_ineq
  -- Rearrange: sumC * G_tot ≤ n_K * log C_comb + N1 * logHeight ψ
  have hmain_log :
      (sumC : ℝ) * G_tot ≤
        n_K * Real.log C_comb + (N1 : ℝ) * Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) := by
    dsimp only [G_tot, n_K]
    linarith
  -- 6. Apply pure algebraic rearrangement
  have hsumK_eq : sumK = sumC + N1 * q := by
    dsimp only [sumK, sumC, N1]
    have hcongr :
        ∑ β ∈ CIndex m q, (K0 - ∑ i : Fin m, β i) =
          ∑ β ∈ CIndex m q, ((D - ∑ i : Fin m, β i) + q) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hβD : 2 * ∑ i : Fin m, β i < D := mem_CIndex_iff.mp hβ
      have hKD : K0 = D + q := by dsimp only [K0, D, paramK, paramD]; ring
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsumC_nat : N1 * D ≤ 2 * sumC := by
    dsimp only [N1, sumC]
    rw [Finset.mul_sum]
    have h1 : (CIndex m q).card * D = ∑ _β ∈ CIndex m q, D := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [h1]
    refine Finset.sum_le_sum fun β hβ => ?_
    have hlt : 2 * ∑ i : Fin m, β i < D := mem_CIndex_iff.mp hβ
    omega
  exact adelic_comb_rearrangement hm hq.two_le rfl rfl hN_eq hN1_pos
    (hN_eq ▸ card_AIndex_add_CIndex_le hm hq.two_le)
    (card_AIndex_le_mul_CIndex hq.pos)
    hsumK_eq hsumC_nat hn_K_pos hB_one hG_pos hmain_log

end NumberFieldSubexponentialAbc
