module

public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!
# Weighted Polynomial Injectivity and Pasten Row Independence over Characteristic-Zero Fields

This module formalizes Lemma 2.1 (injectivity of evaluation on `V` for polynomials of weighted
degree `< D`) and the joint row linear independence and non-singular square minor existence for
Pasten's interpolation matrix over an arbitrary field `K` of characteristic zero (`[Field K]
[CharZero K]`).

## Main Results
* `card_AIndex_le_mul_CIndex` & `card_AIndex_add_CIndex_le`: explicit combinatorial bounds
  `N₀ ≤ (m + 1) * 2 ^ m * N₁` and `N₀ + N₁ ≤ 2 ^ (3 * D)` on the row counts.
* `weighted_binomial_eval_eq_zero_int` / `weighted_binomial_eval_eq_zero`: evaluation on `gridV`
  is injective on weighted-degree `< D` polynomials in the integer binomial basis over `ℤ`, `ℚ`,
  and any characteristic-zero field `K`.
* `exists_nonsingular_submatrix_pastenMatrix`: Pasten's `(N₀ + N₁) × |S|` matrix over any
  characteristic-zero field `K` admits a square `(N₀ + N₁) × (N₀ + N₁)` submatrix with nonzero
  determinant.
-/

set_option autoImplicit false

@[expose] public section

namespace NumberFieldSubexponentialAbc

open scoped Finset BigOperators Matrix

/-! ## Section 1: Parameters, Evaluation Grids `V` and `S`, and Row Index Counts -/

/-- Weighted degree cutoff `D = (m + 1) * q`. -/
def paramD (m q : ℕ) : ℕ := (m + 1) * q

/-- Auxiliary degree parameter `K₀ = (m + 2) * q = D + q`. -/
def paramK (m q : ℕ) : ℕ := (m + 2) * q

/-- Shift `⌈K₀ / 2⌉ = (K₀ + 1) / 2` ensuring `x + shiftC m q ≥ 0` on `gridS`. -/
def shiftC (m q : ℕ) : ℕ := (paramK m q + 1) / 2

/-- Finite set of multi-indices `y : Fin m → ℕ` with `∑ i, y i ≤ B`. -/
def multiIndicesLe (m B : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (B + 1)).filter fun y => ∑ i, y i ≤ B

lemma mem_multiIndicesLe {m B : ℕ} {y : Fin m → ℕ} :
    y ∈ multiIndicesLe m B ↔ ∑ i, y i ≤ B := by
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : y i ≤ ∑ j : Fin m, y j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Evaluation region `V = {(x, y) ∈ ℤ × ℕ^m : |y| ≤ K₀ ∧ 0 ≤ m q x + v · y < K₀}`. -/
def gridV (m q : ℕ) (v : Fin m → ℤ) : Finset (ℤ × (Fin m → ℕ)) :=
  let K0 := paramK m q
  (Finset.Icc (-(K0 : ℤ)) ((K0 : ℤ) + 2) ×ˢ multiIndicesLe m K0).filter fun p =>
    0 ≤ (m : ℤ) * (q : ℤ) * p.1 + ∑ i : Fin m, v i * (p.2 i : ℤ) ∧
      (m : ℤ) * (q : ℤ) * p.1 + ∑ i : Fin m, v i * (p.2 i : ℤ) < (K0 : ℤ)

/-- Shifted union `S = V ∪ (V + (1, 0))`. -/
def gridS (m q : ℕ) (v : Fin m → ℤ) : Finset (ℤ × (Fin m → ℕ)) :=
  gridV m q v ∪ (gridV m q v).image fun p => (p.1 + 1, p.2)

lemma abs_dot_v_le {m q : ℕ} {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ)) (y : Fin m → ℕ) :
    2 * |∑ i : Fin m, v i * (y i : ℤ)| ≤ (m : ℤ) * (q : ℤ) * (∑ i : Fin m, (y i : ℤ)) := by
  calc
    2 * |∑ i : Fin m, v i * (y i : ℤ)|
      ≤ 2 * ∑ i : Fin m, |v i * (y i : ℤ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ i : Fin m, (2 * |v i|) * (y i : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (y i : ℤ)), mul_assoc]
    _ ≤ ∑ i : Fin m, ((m : ℤ) * (q : ℤ)) * (y i : ℤ) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hv i) (by positivity)
    _ = (m : ℤ) * (q : ℤ) * (∑ i : Fin m, (y i : ℤ)) := (Finset.mul_sum _ _ _).symm

lemma mem_gridV_iff {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ)) {x : ℤ} {y : Fin m → ℕ} :
    (x, y) ∈ gridV m q v ↔
      ∑ i, y i ≤ paramK m q ∧
      0 ≤ (m : ℤ) * (q : ℤ) * x + ∑ i, v i * (y i : ℤ) ∧
      (m : ℤ) * (q : ℤ) * x + ∑ i, v i * (y i : ℤ) < (paramK m q : ℤ) := by
  simp only [gridV, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_multiIndicesLe]
  refine ⟨fun h => ⟨h.1.2, h.2.1, h.2.2⟩, fun ⟨hy, h0, hlt⟩ => ⟨⟨?_, hy⟩, h0, hlt⟩⟩
  have hmq_pos : (0 : ℤ) < (m : ℤ) * (q : ℤ) := by
    have : 0 < m * q := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hmq_ge4 : (4 : ℤ) ≤ (m : ℤ) * (q : ℤ) := by
    have : 4 ≤ m * q := Nat.mul_le_mul hm hq
    exact_mod_cast this
  have hdot := abs_dot_v_le hv y
  have hdot_lo : -((m : ℤ) * (q : ℤ) * ∑ i, (y i : ℤ)) ≤ 2 * ∑ i, v i * (y i : ℤ) := by
    linarith [neg_le_abs (∑ i, v i * (y i : ℤ))]
  have hdot_hi : 2 * ∑ i, v i * (y i : ℤ) ≤ (m : ℤ) * (q : ℤ) * ∑ i, (y i : ℤ) := by
    linarith [le_abs_self (∑ i, v i * (y i : ℤ))]
  have hyZ : ∑ i : Fin m, (y i : ℤ) ≤ (paramK m q : ℤ) := by exact_mod_cast hy
  have hK_nn : (0 : ℤ) ≤ (paramK m q : ℤ) := by positivity
  constructor
  · have h1 : -((m : ℤ) * (q : ℤ) * (paramK m q : ℤ)) ≤ 2 * ((m : ℤ) * (q : ℤ) * x) := by
      have : -((m : ℤ) * (q : ℤ) * ∑ i, (y i : ℤ)) ≥ -((m : ℤ) * (q : ℤ) * (paramK m q : ℤ)) := by
        nlinarith
      linarith
    have h2 : (m : ℤ) * (q : ℤ) * (-(paramK m q : ℤ)) ≤ (m : ℤ) * (q : ℤ) * x := by nlinarith
    exact le_of_mul_le_mul_left h2 hmq_pos
  · have h1 : 2 * ((m : ℤ) * (q : ℤ) * x) < 2 * (paramK m q : ℤ) + (m : ℤ) * (q : ℤ) * (paramK m q : ℤ) := by
      have : (m : ℤ) * (q : ℤ) * ∑ i, (y i : ℤ) ≤ (m : ℤ) * (q : ℤ) * (paramK m q : ℤ) := by nlinarith
      linarith
    have h2 : (m : ℤ) * (q : ℤ) * x < (m : ℤ) * (q : ℤ) * ((paramK m q : ℤ) + 2) := by
      nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left h2 hmq_pos.le)

lemma zero_mem_gridV {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ)) :
    ((0 : ℤ), (0 : Fin m → ℕ)) ∈ gridV m q v := by
  rw [mem_gridV_iff hm hq hv]
  have hK : (0 : ℤ) < (paramK m q : ℤ) := by
    dsimp only [paramK]
    positivity
  refine ⟨by simp, by simp, ?_⟩
  simpa using hK

lemma exists_mem_gridV_of_sum_le {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ)) {y : Fin m → ℕ}
    (hy : ∑ i, y i ≤ paramK m q) :
    ∃ x : ℤ, (x, y) ∈ gridV m q v := by
  set M : ℤ := (m : ℤ) * (q : ℤ)
  have hM_pos : 0 < M := by
    dsimp only [M]
    positivity
  set S_vy : ℤ := ∑ i : Fin m, v i * (y i : ℤ)
  set q1 : ℤ := (-S_vy) / M
  set r1 : ℤ := (-S_vy) % M
  have hdiv : M * q1 + r1 = -S_vy := Int.mul_ediv_add_emod (-S_vy) M
  have hr0 : 0 ≤ r1 := Int.emod_nonneg (-S_vy) hM_pos.ne'
  have hrlt : r1 < M := Int.emod_lt_of_pos (-S_vy) hM_pos
  have hM_le_K : M ≤ (paramK m q : ℤ) := by
    dsimp only [M, paramK]
    push_cast
    nlinarith
  by_cases hr_zero : r1 = 0
  · refine ⟨q1, (mem_gridV_iff hm hq hv).mpr ⟨hy, ?_, ?_⟩⟩
    · change 0 ≤ M * q1 + S_vy; linarith
    · change M * q1 + S_vy < (paramK m q : ℤ); linarith
  · have hr1_pos : 1 ≤ r1 := by omega
    refine ⟨q1 + 1, (mem_gridV_iff hm hq hv).mpr ⟨hy, ?_, ?_⟩⟩
    · change 0 ≤ M * (q1 + 1) + S_vy; linarith
    · change M * (q1 + 1) + S_vy < (paramK m q : ℤ); linarith

/-- Nonnegative shifted first coordinate `n(x) = (x + shiftC m q).toNat` on `gridS`. -/
def shiftedX (m q : ℕ) (s : ℤ × (Fin m → ℕ)) : ℕ :=
  (s.1 + (shiftC m q : ℤ)).toNat

lemma gridS_bounds {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ)) {s : ℤ × (Fin m → ℕ)}
    (hs : s ∈ gridS m q v) :
    ∑ i, s.2 i ≤ paramK m q ∧
      0 ≤ s.1 + (shiftC m q : ℤ) ∧
      ((shiftedX m q s : ℤ) = s.1 + (shiftC m q : ℤ)) ∧
      shiftedX m q s + ∑ i, s.2 i ≤ 2 * paramK m q + 4 := by
  have hmq_pos : (0 : ℤ) < (m : ℤ) * (q : ℤ) := by positivity
  have hmq_ge4 : (4 : ℤ) ≤ (m : ℤ) * (q : ℤ) := by
    have : 4 ≤ m * q := Nat.mul_le_mul hm hq
    exact_mod_cast this
  have hV_ineq : ∀ p ∈ gridV m q v,
      ∑ i, p.2 i ≤ paramK m q ∧
      -(∑ i : Fin m, (p.2 i : ℤ)) ≤ 2 * p.1 ∧
      2 * p.1 ≤ 4 + ∑ i : Fin m, (p.2 i : ℤ) := by
    intro p hp
    rcases p with ⟨x, y⟩
    obtain ⟨hy, h0, hlt⟩ := (mem_gridV_iff hm hq hv).mp hp
    have hdot := abs_dot_v_le hv y
    have hdot_lo : -((m : ℤ) * (q : ℤ) * ∑ i, (y i : ℤ)) ≤ 2 * ∑ i, v i * (y i : ℤ) := by
      linarith [neg_le_abs (∑ i, v i * (y i : ℤ))]
    have hdot_hi : 2 * ∑ i, v i * (y i : ℤ) ≤ (m : ℤ) * (q : ℤ) * ∑ i, (y i : ℤ) := by
      linarith [le_abs_self (∑ i, v i * (y i : ℤ))]
    dsimp only
    refine ⟨hy, ?_, ?_⟩
    · have : (m : ℤ) * (q : ℤ) * (-(∑ i : Fin m, (y i : ℤ))) ≤ (m : ℤ) * (q : ℤ) * (2 * x) := by
        linarith
      exact le_of_mul_le_mul_left this hmq_pos
    · have hK_le : (paramK m q : ℤ) ≤ 2 * ((m : ℤ) * (q : ℤ)) := by
        dsimp only [paramK]
        push_cast
        nlinarith
      have : (m : ℤ) * (q : ℤ) * (2 * x) < (m : ℤ) * (q : ℤ) * (4 + ∑ i : Fin m, (y i : ℤ)) := by
        nlinarith
      have hlt2 : 2 * x < 4 + ∑ i : Fin m, (y i : ℤ) :=
        lt_of_mul_lt_mul_left this hmq_pos.le
      omega
  have hS : ∑ i, s.2 i ≤ paramK m q ∧
      -(∑ i : Fin m, (s.2 i : ℤ)) ≤ 2 * s.1 ∧
      2 * s.1 ≤ 6 + ∑ i : Fin m, (s.2 i : ℤ) := by
    rcases Finset.mem_union.mp hs with hV | himg
    · obtain ⟨h1, h2, h3⟩ := hV_ineq s hV
      exact ⟨h1, h2, by omega⟩
    · rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hV_ineq p hp
      dsimp only
      exact ⟨h1, by omega, by omega⟩
  obtain ⟨hy, hlow, hhigh⟩ := hS
  have hyZ : ∑ i : Fin m, (s.2 i : ℤ) ≤ (paramK m q : ℤ) := by exact_mod_cast hy
  have hshift : (paramK m q : ℤ) ≤ 2 * (shiftC m q : ℤ) ∧
      2 * (shiftC m q : ℤ) ≤ (paramK m q : ℤ) + 1 := by
    dsimp only [shiftC]
    omega
  have hnonneg : 0 ≤ s.1 + (shiftC m q : ℤ) := by omega
  have htoNat : ((shiftedX m q s : ℤ) = s.1 + (shiftC m q : ℤ)) :=
    Int.toNat_of_nonneg hnonneg
  have hsum_upper : shiftedX m q s + ∑ i, s.2 i ≤ 2 * paramK m q + 4 := by
    suffices ((shiftedX m q s + ∑ i, s.2 i : ℕ) : ℤ) ≤ ((2 * paramK m q + 4 : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast
    rw [htoNat]
    omega
  exact ⟨hy, hnonneg, htoNat, hsum_upper⟩

/-- Row index set for `A_{r, ν}`: `{(r, ν) ∈ ℕ × ℕ^m : q * r + |ν| < D}`. -/
def AIndex (m q : ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  let D := paramD m q
  (Finset.range (m + 1) ×ˢ multiIndicesLe m D).filter fun p =>
    q * p.1 + ∑ i, p.2 i < D

lemma mem_AIndex_iff {m q : ℕ} (hq : 1 ≤ q) {r : ℕ} {ν : Fin m → ℕ} :
    (r, ν) ∈ AIndex m q ↔ q * r + ∑ i, ν i < paramD m q := by
  simp only [AIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_multiIndicesLe]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, by omega⟩, h⟩⟩
  have h1 : q * r < q * (m + 1) := by
    dsimp only [paramD] at h
    rw [mul_comm (m + 1) q] at h
    omega
  exact (Nat.mul_lt_mul_left hq).mp h1

/-- Row index set for `C_β`: `{β ∈ ℕ^m : 2 * |β| < D}` (i.e. `|β| < D / 2`). -/
def CIndex (m q : ℕ) : Finset (Fin m → ℕ) :=
  let D := paramD m q
  (multiIndicesLe m D).filter fun β => 2 * (∑ i, β i) < D

lemma mem_CIndex_iff {m q : ℕ} {β : Fin m → ℕ} :
    β ∈ CIndex m q ↔ 2 * (∑ i, β i) < paramD m q := by
  simp only [CIndex, Finset.mem_filter, mem_multiIndicesLe]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

lemma zero_mem_CIndex {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (0 : Fin m → ℕ) ∈ CIndex m q := by
  rw [mem_CIndex_iff]
  dsimp only [paramD]
  simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero]
  exact Nat.mul_pos (by omega) hq

/-- Row count comparison `N₀ ≤ (m + 1) * 2 ^ m * N₁` via `ν = 2 * β + η` with `η ∈ {0, 1}^m`. -/
lemma card_AIndex_le_mul_CIndex {m q : ℕ} (hq : 1 ≤ q) :
    (AIndex m q).card ≤ (m + 1) * 2 ^ m * (CIndex m q).card := by
  let B2 : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range 2
  have hB2_card : B2.card = 2 ^ m := by
    simp [B2]
  let Target := Finset.range (m + 1) ×ˢ (CIndex m q ×ˢ B2)
  have hTarget_card : Target.card = (m + 1) * 2 ^ m * (CIndex m q).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_range, hB2_card]
    ring
  rw [← hTarget_card]
  refine Finset.card_le_card_of_injOn
    (fun p => (p.1, (fun i => p.2 i / 2, fun i => p.2 i % 2)))
    (fun p hp => ?_)
    (fun p₁ _ p₂ _ heq => ?_)
  · rw [Finset.mem_coe] at hp
    have hwt : q * p.1 + ∑ i, p.2 i < paramD m q := (mem_AIndex_iff hq).mp hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_range, mem_CIndex_iff]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have h1 : q * p.1 < q * (m + 1) := by
        dsimp only [paramD] at hwt
        rw [mul_comm (m + 1) q] at hwt
        omega
      exact (Nat.mul_lt_mul_left hq).mp h1
    · have hsum_le : 2 * ∑ i : Fin m, (p.2 i / 2) ≤ ∑ i : Fin m, p.2 i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (p.2 i) 2
      omega
    · simp only [B2, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => Nat.mod_lt (p.2 i) (by decide)
  · dsimp only at heq
    have hr : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
    have hpair := Prod.mk.inj (Prod.mk.inj heq).2
    have hdiv : ∀ i, p₁.2 i / 2 = p₂.2 i / 2 := congr_fun hpair.1
    have hmod : ∀ i, p₁.2 i % 2 = p₂.2 i % 2 := congr_fun hpair.2
    ext1
    · exact hr
    · ext i
      rw [← Nat.div_add_mod (p₁.2 i) 2, ← Nat.div_add_mod (p₂.2 i) 2, hdiv i, hmod i]

private lemma sum_two_pow_sub_le (m B : ℕ) :
    ∑ k ∈ Finset.range (B + 1), 2 ^ (B - k + m + 1) ≤ 2 ^ (B + m + 2) := by
  induction B with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_sub, zero_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ B ihB =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hrewrite :
        ∑ x ∈ Finset.range (B + 1), 2 ^ (B + 1 - (x + 1) + m + 1) =
          ∑ x ∈ Finset.range (B + 1), 2 ^ (B - x + m + 1) :=
      Finset.sum_congr rfl fun x _ => by congr 1; omega
    rw [hrewrite]
    have hpow : 2 ^ (B + m + 2) + 2 ^ (B + 1 + m + 1) = 2 ^ (B + 1 + m + 2) := by
      have h1 : B + 1 + m + 1 = B + m + 2 := by omega
      have h2 : B + 1 + m + 2 = (B + m + 2) + 1 := by omega
      rw [h1, h2]
      ring
    omega

/-- Induction bound `#multiIndicesLe m B ≤ 2 ^ (B + m + 1)`. -/
lemma card_multiIndicesLe_le {m B : ℕ} :
    (multiIndicesLe m B).card ≤ 2 ^ (B + m + 1) := by
  revert B
  induction m with
  | zero =>
    intro B
    have h1 : (multiIndicesLe 0 B).card ≤ (Finset.univ : Finset (Fin 0 → ℕ)).card :=
      Finset.card_le_univ _
    have h2 : (Finset.univ : Finset (Fin 0 → ℕ)).card = 1 := by simp
    have h3 : 1 ≤ 2 ^ (B + 0 + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  | succ m ih =>
    intro B
    let Fib := (Finset.range (B + 1)).sigma fun k => multiIndicesLe m (B - k)
    have hinj : (multiIndicesLe (m + 1) B).card ≤ Fib.card := by
      refine Finset.card_le_card_of_injOn
        (fun y => ⟨y 0, fun i : Fin m => y i.succ⟩)
        (fun y hy => ?_)
        (fun y₁ _ y₂ _ heq => ?_)
      · rw [Finset.mem_coe, mem_multiIndicesLe, Fin.sum_univ_succ] at hy
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, mem_multiIndicesLe]
        dsimp only
        exact ⟨by omega, by omega⟩
      · dsimp only at heq
        have h0 : y₁ 0 = y₂ 0 := (Sigma.mk.inj_iff.mp heq).1
        have hrest : (fun i : Fin m => y₁ i.succ) = (fun i : Fin m => y₂ i.succ) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        ext j
        refine Fin.cases h0 (fun i => congr_fun hrest i) j
    refine hinj.trans ?_
    rw [Finset.card_sigma]
    have hsum :
        ∑ k ∈ Finset.range (B + 1), (multiIndicesLe m (B - k)).card ≤
          ∑ k ∈ Finset.range (B + 1), 2 ^ (B - k + m + 1) :=
      Finset.sum_le_sum fun k _ => ih
    refine hsum.trans ?_
    rw [show B + (m + 1) + 1 = B + m + 2 by omega]
    exact sum_two_pow_sub_le m B

/-- Total row count bound `N₀ + N₁ ≤ 2 ^ (3 * D)` for `m ≥ 2`, `q ≥ 2`. -/
lemma card_AIndex_add_CIndex_le {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    (AIndex m q).card + (CIndex m q).card ≤ 2 ^ (3 * paramD m q) := by
  set D := paramD m q
  have hD : 2 * (m + 1) ≤ D := by
    dsimp only [D, paramD]
    nlinarith
  have hA_sub : AIndex m q ⊆ Finset.range (m + 1) ×ˢ multiIndicesLe m D :=
    Finset.filter_subset _ _
  have hC_sub : CIndex m q ⊆ multiIndicesLe m D :=
    Finset.filter_subset _ _
  have hA_le : (AIndex m q).card ≤ (m + 1) * 2 ^ (D + m + 1) := by
    calc
      (AIndex m q).card ≤ (Finset.range (m + 1) ×ˢ multiIndicesLe m D).card :=
        Finset.card_le_card hA_sub
      _ = (m + 1) * (multiIndicesLe m D).card := by
        rw [Finset.card_product, Finset.card_range]
      _ ≤ (m + 1) * 2 ^ (D + m + 1) :=
        Nat.mul_le_mul_left (m + 1) card_multiIndicesLe_le
  have hC_le : (CIndex m q).card ≤ 2 ^ (D + m + 1) :=
    (Finset.card_le_card hC_sub).trans card_multiIndicesLe_le
  have hm2 : m + 2 ≤ 2 ^ D := by
    have hlt : m + 2 < D := by omega
    exact (Nat.lt_two_pow_self (n := m + 2)).le.trans (Nat.pow_le_pow_right (by decide) hlt.le)
  have hexp : D + (D + m + 1) ≤ 3 * D := by omega
  calc
    (AIndex m q).card + (CIndex m q).card
      ≤ (m + 1) * 2 ^ (D + m + 1) + 2 ^ (D + m + 1) := Nat.add_le_add hA_le hC_le
    _ = (m + 2) * 2 ^ (D + m + 1) := by ring
    _ ≤ 2 ^ D * 2 ^ (D + m + 1) := Nat.mul_le_mul_right _ hm2
    _ = 2 ^ (D + (D + m + 1)) := (pow_add 2 D (D + m + 1)).symm
    _ ≤ 2 ^ (3 * D) := Nat.pow_le_pow_right (by decide) hexp

/-! ## Section 2: Integer Binomial Basis, Forward Differences, and `q^D`-Periodicity Modulo `q` -/

/-- Generalized integer binomial coefficient `C(n, r) ∈ ℤ` for all `n : ℤ` and `r : ℕ`. -/
def intChoose : ℤ → ℕ → ℤ
  | Int.ofNat t, r => (Nat.choose t r : ℤ)
  | Int.negSucc t, r => (-1 : ℤ) ^ r * (Nat.choose (t + r) r : ℤ)

@[simp]
lemma intChoose_zero_right (n : ℤ) : intChoose n 0 = 1 := by
  cases n <;> simp [intChoose]

@[simp]
lemma intChoose_ofNat (t r : ℕ) : intChoose (t : ℤ) r = (Nat.choose t r : ℤ) := rfl

/-- Pascal's forward-difference identity `C(n + 1, r + 1) - C(n, r + 1) = C(n, r)` for all `n : ℤ`. -/
lemma intChoose_add_one_sub (n : ℤ) (r : ℕ) :
    intChoose (n + 1) (r + 1) - intChoose n (r + 1) = intChoose n r := by
  cases n with
  | ofNat t =>
    have h1 : (Int.ofNat t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := rfl
    rw [h1]
    simp only [Int.ofNat_eq_natCast, intChoose_ofNat, Nat.choose_succ_succ]
    push_cast
    ring
  | negSucc t =>
    cases t with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + 1 = ((0 : ℕ) : ℤ) := rfl
      rw [h1, intChoose_ofNat]
      simp only [intChoose, zero_add, Nat.choose_zero_succ, Nat.choose_self, pow_succ]
      push_cast
      ring
    | succ t =>
      have h1 : (Int.negSucc (t + 1) : ℤ) + 1 = Int.negSucc t := rfl
      rw [h1]
      simp only [intChoose]
      have h2 : t + 1 + (r + 1) = (t + (r + 1)) + 1 := by omega
      have h3 : t + (r + 1) = t + 1 + r := by omega
      rw [h2, Nat.choose_succ_succ, h3, pow_succ]
      push_cast
      ring

/-- Every integer shift `intChoose (n + k) r - intChoose n r` is a `ℤ`-linear combination
(with coefficients independent of `n`) of `intChoose n i` for `i < r`. -/
lemma intChoose_add_sub_eq_sum_lt (k : ℤ) :
    ∀ r : ℕ, ∃ c : ℕ → ℤ, ∀ n : ℤ,
      intChoose (n + k) r - intChoose n r = ∑ i ∈ Finset.range r, c i * intChoose n i := by
  let P_shift : ℤ → Prop := fun s =>
    ∀ r : ℕ, ∃ c : ℕ → ℤ, ∀ n : ℤ,
      intChoose (n + s) r - intChoose n r = ∑ i ∈ Finset.range r, c i * intChoose n i
  have h_zero : P_shift 0 := fun r => ⟨fun _ => 0, fun n => by simp⟩
  have h_one : P_shift 1 := by
    intro r
    cases r with
    | zero => exact ⟨fun _ => 0, fun n => by simp⟩
    | succ r =>
      refine ⟨fun i => if i = r then 1 else 0, fun n => ?_⟩
      rw [intChoose_add_one_sub, Finset.sum_range_succ]
      have hzero : ∑ x ∈ Finset.range r, (if x = r then (1 : ℤ) else 0) * intChoose n x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have : x ≠ r := (Finset.mem_range.mp hx).ne
          simp [this]
      rw [hzero]
      simp
  have h_neg_one : P_shift (-1) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero => exact ⟨fun _ => 0, fun n => by simp⟩
      | succ r =>
        obtain ⟨c', hc'⟩ := ih r (Nat.lt_succ_self r)
        refine ⟨fun i => if i < r then -c' i else if i = r then -1 else 0, fun n => ?_⟩
        have hpas := intChoose_add_one_sub (n + (-1)) r
        have hn1 : n + (-1) + 1 = n := by omega
        rw [hn1] at hpas
        have hstep := hc' n
        rw [Finset.sum_range_succ]
        have hlow :
            ∑ x ∈ Finset.range r,
                (if x < r then -c' x else if x = r then (-1 : ℤ) else 0) * intChoose n x =
              -(∑ x ∈ Finset.range r, c' x * intChoose n x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hlt : x < r := Finset.mem_range.mp hx
          simp [hlt]
        rw [hlow]
        simp only [lt_self_iff_false, ↓reduceIte, neg_mul, one_mul]
        linarith
  have h_add : ∀ s₁ s₂ : ℤ, P_shift s₁ → P_shift s₂ → P_shift (s₁ + s₂) := by
    intro s₁ s₂ hs₁ hs₂ r
    obtain ⟨c₁, hc₁⟩ := hs₁ r
    obtain ⟨c₂, hc₂⟩ := hs₂ r
    choose d hd using fun i => hs₁ i
    refine ⟨fun j => c₁ j + c₂ j + ∑ i ∈ Finset.range r, if j < i then c₂ i * d i j else 0,
      fun n => ?_⟩
    have h1 := hc₁ n
    have h2 := hc₂ (n + s₁)
    have hsplit : n + (s₁ + s₂) = (n + s₁) + s₂ := by omega
    -- Expand ∑_{i < r} c₂ i * intChoose (n + s₁) i
    have hexp :
        ∑ i ∈ Finset.range r, c₂ i * intChoose (n + s₁) i =
          ∑ i ∈ Finset.range r, c₂ i * intChoose n i +
            ∑ j ∈ Finset.range r,
              (∑ i ∈ Finset.range r, if j < i then c₂ i * d i j else 0) * intChoose n j := by
      have hterm : ∀ i ∈ Finset.range r,
          c₂ i * intChoose (n + s₁) i =
            c₂ i * intChoose n i +
              ∑ j ∈ Finset.range r, (if j < i then c₂ i * d i j else 0) * intChoose n j := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hdi := hd i n
        have hsub_sum :
            ∑ j ∈ Finset.range r, (if j < i then c₂ i * d i j else 0) * intChoose n j =
              c₂ i * ∑ j ∈ Finset.range i, d i j * intChoose n j := by
          rw [Finset.mul_sum]
          have heq_sub :
              ∑ j ∈ Finset.range i, c₂ i * (d i j * intChoose n j) =
                ∑ j ∈ Finset.range i, (if j < i then c₂ i * d i j else 0) * intChoose n j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < i := Finset.mem_range.mp hj
            simp [hlt, mul_assoc]
          rw [heq_sub]
          symm
          refine Finset.sum_subset (Finset.range_mono hir.le) fun j hj hj_not => ?_
          have : ¬ j < i := fun hlt => hj_not (Finset.mem_range.mpr hlt)
          simp [this]
        rw [hsub_sum]
        have hstep : intChoose (n + s₁) i = intChoose n i + ∑ j ∈ Finset.range i, d i j * intChoose n j := by
          linarith
        rw [hstep, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    have hlin :
        intChoose (n + (s₁ + s₂)) r - intChoose n r =
          (intChoose ((n + s₁) + s₂) r - intChoose (n + s₁) r) +
            (intChoose (n + s₁) r - intChoose n r) := by
      rw [hsplit]
      ring
    rw [hlin, h2, h1, hexp]
    have hcomb :
        (∑ i ∈ Finset.range r, c₂ i * intChoose n i +
            ∑ j ∈ Finset.range r,
              (∑ i ∈ Finset.range r, if j < i then c₂ i * d i j else 0) * intChoose n j) +
          ∑ i ∈ Finset.range r, c₁ i * intChoose n i =
        ∑ j ∈ Finset.range r,
          (c₁ j + c₂ j + ∑ i ∈ Finset.range r, if j < i then c₂ i * d i j else 0) *
            intChoose n j := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      ring
    exact hcomb
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · induction m with
    | zero => exact h_zero
    | succ m ihm =>
      push_cast
      exact h_add (m : ℤ) 1 ihm h_one
  · induction m with
    | zero =>
      change P_shift 0
      exact h_zero
    | succ m ihm =>
      have : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) + (-1) := by push_cast; ring
      rw [this]
      exact h_add (-(m : ℤ)) (-1) ihm h_neg_one

/-- Step-`δ` forward difference operator `(Δ_δ f)(n) = f(n + δ) - f(n)` on `ℤ → ZMod q`. -/
def fwdDiffStep (q : ℕ) (δ : ℤ) (f : ℤ → ZMod q) : ℤ → ZMod q :=
  fun n => f (n + δ) - f n

/-- For prime `q` and any step `δ : ℤ`, shifting by `q * δ` on `ℤ → ZMod q` equals `id + Δ_δ^[q]`. -/
lemma shift_prime_mul_eq_add_iterate_fwdDiffStep {q : ℕ} (hq : q.Prime) (δ : ℤ)
    (f : ℤ → ZMod q) (n : ℤ) :
    f (n + (q : ℤ) * δ) = f n + ((fwdDiffStep q δ)^[q] f) n := by
  have hcomm : ∀ (j : ℕ) (h : ℤ → ZMod q) (y : ℤ),
      ((fwdDiffStep q δ)^[j] h) (y + δ) =
        ((fwdDiffStep q δ)^[j] h) y + ((fwdDiffStep q δ)^[j + 1] h) y := by
    intro j
    induction j with
    | zero =>
      intro h y
      change h (y + δ) = h y + (h (y + δ) - h y)
      ring
    | succ j ihj =>
      intro h y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ihj (fwdDiffStep q δ h) y
  have hnewton : ∀ (k : ℕ) (g : ℤ → ZMod q) (x : ℤ),
      g (x + (k : ℤ) * δ) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod q) * ((fwdDiffStep q δ)^[j] g) x := by
    intro k
    induction k with
    | zero =>
      intro g x
      simp
    | succ k ih =>
      intro g x
      have hx : x + ((k + 1 : ℕ) : ℤ) * δ = (x + δ) + (k : ℤ) * δ := by push_cast; ring
      rw [hx, ih g (x + δ)]
      simp_rw [hcomm, mul_add, Finset.sum_add_distrib]
      have h1 :
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod q) * ((fwdDiffStep q δ)^[j] g) x =
            g x + ∑ i ∈ Finset.range k, (Nat.choose k (i + 1) : ZMod q) * ((fwdDiffStep q δ)^[i + 1] g) x := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq]
        ring
      have h2 :
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ZMod q) * ((fwdDiffStep q δ)^[j + 1] g) x =
            (∑ j ∈ Finset.range k, (Nat.choose k j : ZMod q) * ((fwdDiffStep q δ)^[j + 1] g) x) +
              ((fwdDiffStep q δ)^[k + 1] g) x := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul]
      have h3 :
          ∑ j ∈ Finset.range (k + 1 + 1),
              (Nat.choose (k + 1) j : ZMod q) * ((fwdDiffStep q δ)^[j] g) x =
            g x +
              (∑ i ∈ Finset.range k, (Nat.choose (k + 1) (i + 1) : ZMod q) * ((fwdDiffStep q δ)^[i + 1] g) x) +
              ((fwdDiffStep q δ)^[k + 1] g) x := by
        rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
          Function.iterate_zero, id_eq]
        ring
      have hsum_eq :
          ∑ i ∈ Finset.range k, (Nat.choose k (i + 1) : ZMod q) * ((fwdDiffStep q δ)^[i + 1] g) x +
              ∑ j ∈ Finset.range k, (Nat.choose k j : ZMod q) * ((fwdDiffStep q δ)^[j + 1] g) x =
            ∑ i ∈ Finset.range k,
              (Nat.choose (k + 1) (i + 1) : ZMod q) * ((fwdDiffStep q δ)^[i + 1] g) x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ k i]
        push_cast
        ring
      rw [h1, h2, h3, ← hsum_eq]
      ring
  rw [hnewton q f n, Finset.sum_range_succ]
  obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  subst hq'
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_zero_right,
    Function.iterate_zero, id_eq]
  have hmid_zero :
      ∑ i ∈ Finset.range q',
          (Nat.choose (q' + 1) (i + 1) : ZMod (q' + 1)) *
            ((fwdDiffStep (q' + 1) δ)^[i + 1] f) n = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i + 1 < q' + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
    have hdvd : (q' + 1) ∣ Nat.choose (q' + 1) (i + 1) :=
      Nat.Prime.dvd_choose_self hq (Nat.succ_ne_zero i) hi_lt
    have hcast : (Nat.choose (q' + 1) (i + 1) : ZMod (q' + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff (Nat.choose (q' + 1) (i + 1)) (q' + 1)).mpr hdvd
    rw [hcast, zero_mul]
  rw [hmid_zero, zero_add]

/-- Iterating `Δ_1` `q ^ s` times on `ℤ → ZMod q` equals `Δ_{q ^ s}`. -/
lemma fwdDiffStep_prime_pow {q : ℕ} (hq : q.Prime) (s : ℕ) :
    fwdDiffStep q ((q ^ s : ℕ) : ℤ) = (fwdDiffStep q 1)^[q ^ s] := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    ext f n
    have hstep := shift_prime_mul_eq_add_iterate_fwdDiffStep hq ((q ^ s : ℕ) : ℤ) f n
    have hpow : ((q ^ (s + 1) : ℕ) : ℤ) = (q : ℤ) * ((q ^ s : ℕ) : ℤ) := by
      rw [pow_succ']
      push_cast
      rfl
    have hdiff : fwdDiffStep q ((q ^ (s + 1) : ℕ) : ℤ) f n =
        ((fwdDiffStep q ((q ^ s : ℕ) : ℤ))^[q] f) n := by
      dsimp only [fwdDiffStep]
      rw [hpow, hstep]
      ring
    rw [hdiff, ih, ← Function.iterate_mul, pow_succ]

/-- `q ^ s`-periodicity of `intChoose n r` modulo prime `q` whenever `r < q ^ s`. -/
lemma intChoose_add_prime_pow_mod {q : ℕ} (hq : q.Prime) {s r : ℕ} (hr : r < q ^ s)
    (n : ℤ) (t : ℕ) :
    ((intChoose (n + (t : ℤ) * ((q ^ s : ℕ) : ℤ)) r : ℤ) : ZMod q) =
      ((intChoose n r : ℤ) : ZMod q) := by
  let g_r : ℕ → (ℤ → ZMod q) := fun d x => ((intChoose x d : ℤ) : ZMod q)
  have h_diff_succ : ∀ d : ℕ, fwdDiffStep q 1 (g_r (d + 1)) = g_r d := by
    intro d
    ext x
    dsimp only [fwdDiffStep, g_r]
    rw [← Int.cast_sub, intChoose_add_one_sub]
  have h_diff_zero : fwdDiffStep q 1 (g_r 0) = 0 := by
    ext x
    dsimp only [fwdDiffStep, g_r]
    simp
  have h_iter_zero : ∀ (k d : ℕ), d < k → (fwdDiffStep q 1)^[k] (g_r d) = 0 := by
    intro k
    induction k with
    | zero =>
      intro d hd
      omega
    | succ k ih =>
      intro d hd
      cases d with
      | zero =>
        rw [Function.iterate_succ_apply, h_diff_zero]
        have h0 : ∀ m : ℕ, (fwdDiffStep q 1)^[m] (0 : ℤ → ZMod q) = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply', ihm]
            ext x; simp [fwdDiffStep]
        exact h0 k
      | succ d =>
        rw [Function.iterate_succ_apply, h_diff_succ]
        exact ih d (by omega)
  have hone_step : ∀ x : ℤ, g_r r (x + ((q ^ s : ℕ) : ℤ)) = g_r r x := by
    intro x
    have h1 : g_r r (x + ((q ^ s : ℕ) : ℤ)) - g_r r x =
        fwdDiffStep q ((q ^ s : ℕ) : ℤ) (g_r r) x := rfl
    have h2 : fwdDiffStep q ((q ^ s : ℕ) : ℤ) (g_r r) = 0 := by
      rw [fwdDiffStep_prime_pow hq s]
      exact h_iter_zero (q ^ s) r hr
    have h3 : g_r r (x + ((q ^ s : ℕ) : ℤ)) - g_r r x = 0 := by
      rw [h1, h2]; rfl
    exact sub_eq_zero.mp h3
  induction t with
  | zero =>
    simp
  | succ t iht =>
    have harg : n + ((t + 1 : ℕ) : ℤ) * ((q ^ s : ℕ) : ℤ) =
        (n + (t : ℤ) * ((q ^ s : ℕ) : ℤ)) + ((q ^ s : ℕ) : ℤ) := by
      push_cast; ring
    change g_r r (n + ((t + 1 : ℕ) : ℤ) * ((q ^ s : ℕ) : ℤ)) = g_r r n
    rw [harg, hone_step]
    exact iht

/-! ## Section 3A: Weighted Binomial Span, Degree Lowering, and Nonvanishing on `Ω` Modulo `q` -/

/-- Integer binomial basis polynomial `C(x + c₀, r) * ∏_i C(y_i, ν_i)`. -/
def intBinomBasis {m : ℕ} (c₀ : ℤ) (p : ℕ × (Fin m → ℕ)) (x : ℤ) (y : Fin m → ℕ) : ℤ :=
  intChoose (x + c₀) p.1 * ∏ i : Fin m, (Nat.choose (y i) (p.2 i) : ℤ)

/-- Finite index set of pairs `(r, ν)` of weighted degree `q * r + |ν| < w` (for `q ≥ 1`). -/
def weightedBasisSet (m q w : ℕ) : Finset (ℕ × (Fin m → ℕ)) :=
  (Finset.range w ×ˢ multiIndicesLe m w).filter fun p => q * p.1 + ∑ i, p.2 i < w

lemma mem_weightedBasisSet_iff {m q w : ℕ} (hq : 1 ≤ q) {p : ℕ × (Fin m → ℕ)} :
    p ∈ weightedBasisSet m q w ↔ q * p.1 + ∑ i, p.2 i < w := by
  simp only [weightedBasisSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    mem_multiIndicesLe]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, by omega⟩, h⟩⟩
  have h1 : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq
  omega

lemma weightedBasisSet_paramD_eq_AIndex {m q : ℕ} (hq : 1 ≤ q) :
    weightedBasisSet m q (paramD m q) = AIndex m q := by
  ext ⟨r, ν⟩
  rw [mem_weightedBasisSet_iff hq, mem_AIndex_iff hq]

/-- Predicate stating that `F : ℤ → (Fin m → ℕ) → ℤ` lies in the `ℤ`-span of integer binomial
basis polynomials of weighted degree `< w`. -/
def InWeightedSpan (m q w : ℕ) (c₀ : ℤ) (F : ℤ → (Fin m → ℕ) → ℤ) : Prop :=
  ∃ coeff : (ℕ × (Fin m → ℕ)) → ℤ,
    ∀ x y, F x y = ∑ p ∈ weightedBasisSet m q w, coeff p * intBinomBasis c₀ p x y

lemma InWeightedSpan.eq_zero_of_zero {m q : ℕ} {c₀ : ℤ} {F : ℤ → (Fin m → ℕ) → ℤ}
    (hF : InWeightedSpan m q 0 c₀ F) : ∀ x y, F x y = 0 := by
  obtain ⟨coeff, hcoeff⟩ := hF
  intro x y
  rw [hcoeff x y]
  have hemp : weightedBasisSet m q 0 = ∅ := by
    ext p
    simp [weightedBasisSet]
  rw [hemp, Finset.sum_empty]

lemma InWeightedSpan.zero_fn (m q w : ℕ) (c₀ : ℤ) :
    InWeightedSpan m q w c₀ (fun _ _ => 0) :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

lemma InWeightedSpan.add {m q w : ℕ} {c₀ : ℤ} {F₁ F₂ : ℤ → (Fin m → ℕ) → ℤ}
    (h₁ : InWeightedSpan m q w c₀ F₁) (h₂ : InWeightedSpan m q w c₀ F₂) :
    InWeightedSpan m q w c₀ (fun x y => F₁ x y + F₂ x y) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨fun p => c₁ p + c₂ p, fun x y => ?_⟩
  dsimp only
  rw [hc₁ x y, hc₂ x y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

lemma InWeightedSpan.smul {m q w : ℕ} {c₀ : ℤ} (a : ℤ) {F : ℤ → (Fin m → ℕ) → ℤ}
    (h : InWeightedSpan m q w c₀ F) :
    InWeightedSpan m q w c₀ (fun x y => a * F x y) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun p => a * c p, fun x y => ?_⟩
  dsimp only
  rw [hc x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

lemma InWeightedSpan.sum {α : Type*} {m q w : ℕ} {c₀ : ℤ} (S : Finset α)
    (F : α → ℤ → (Fin m → ℕ) → ℤ) (h : ∀ a ∈ S, InWeightedSpan m q w c₀ (F a)) :
    InWeightedSpan m q w c₀ (fun x y => ∑ a ∈ S, F a x y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using InWeightedSpan.zero_fn m q w c₀
  | @insert a S ha ih =>
    have h1 : InWeightedSpan m q w c₀ (F a) := h a (Finset.mem_insert_self a S)
    have h2 : InWeightedSpan m q w c₀ (fun x y => ∑ b ∈ S, F b x y) :=
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨c_add, hc_add⟩ := InWeightedSpan.add h1 h2
    refine ⟨c_add, fun x y => ?_⟩
    dsimp only at hc_add ⊢
    rw [Finset.sum_insert ha]
    exact hc_add x y

lemma InWeightedSpan.basis_mem {m q w : ℕ} (hq : 1 ≤ q) (c₀ : ℤ)
    {p : ℕ × (Fin m → ℕ)} (hp : q * p.1 + ∑ i, p.2 i < w) :
    InWeightedSpan m q w c₀ (intBinomBasis c₀ p) := by
  classical
  have hmem : p ∈ weightedBasisSet m q w := (mem_weightedBasisSet_iff hq).mpr hp
  refine ⟨fun p' => if p' = p then 1 else 0, fun x y => ?_⟩
  simp [hmem]

/-- Forward difference in `x` lowers weighted degree by `q`. -/
lemma InWeightedSpan.diff_x {m q w : ℕ} (hq : 1 ≤ q) {c₀ : ℤ} {F : ℤ → (Fin m → ℕ) → ℤ}
    (hF : InWeightedSpan m q w c₀ F) :
    InWeightedSpan m q (w - q) c₀ (fun x y => F (x + 1) y - F x y) := by
  obtain ⟨coeff, hcoeff⟩ := hF
  have hrew : (fun x y => F (x + 1) y - F x y) =
      fun x y => ∑ p ∈ weightedBasisSet m q w,
        coeff p * (intBinomBasis c₀ p (x + 1) y - intBinomBasis c₀ p x y) := by
    ext x y
    rw [hcoeff (x + 1) y, hcoeff x y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrew]
  refine InWeightedSpan.sum (weightedBasisSet m q w) _ fun p hp => ?_
  refine InWeightedSpan.smul (coeff p) ?_
  have hwt : q * p.1 + ∑ i, p.2 i < w := (mem_weightedBasisSet_iff hq).mp hp
  rcases p with ⟨r, ν⟩
  cases r with
  | zero =>
    have hzero : (fun x y => intBinomBasis c₀ (0, ν) (x + 1) y - intBinomBasis c₀ (0, ν) x y) =
        fun _ _ => 0 := by
      ext x y
      simp [intBinomBasis]
    rw [hzero]
    exact InWeightedSpan.zero_fn m q (w - q) c₀
  | succ r =>
    have heq : (fun x y => intBinomBasis c₀ (r + 1, ν) (x + 1) y - intBinomBasis c₀ (r + 1, ν) x y) =
        intBinomBasis c₀ (r, ν) := by
      ext x y
      dsimp only [intBinomBasis]
      have harg : x + 1 + c₀ = (x + c₀) + 1 := by omega
      rw [harg, ← sub_mul, intChoose_add_one_sub]
    rw [heq]
    refine InWeightedSpan.basis_mem hq c₀ ?_
    dsimp only at hwt ⊢
    have : q * (r + 1) = q * r + q := by ring
    omega

/-- Combined forward difference `(x, y) ↦ (x + k, y + e_i) - (x, y)` lowers weighted degree by `≥ 1`. -/
lemma InWeightedSpan.diff_xy {m q w : ℕ} (hq : 1 ≤ q) {c₀ : ℤ} (k : ℤ) (i : Fin m)
    {F : ℤ → (Fin m → ℕ) → ℤ} (hF : InWeightedSpan m q w c₀ F) :
    InWeightedSpan m q (w - 1) c₀ (fun x y => F (x + k) (y + Pi.single i (1 : ℕ)) - F x y) := by
  classical
  let e_i : Fin m → ℕ := Pi.single i (1 : ℕ)
  change InWeightedSpan m q (w - 1) c₀ (fun x y => F (x + k) (y + e_i) - F x y)
  obtain ⟨coeff, hcoeff⟩ := hF
  have hrew : (fun x y => F (x + k) (y + e_i) - F x y) =
      fun x y => ∑ p ∈ weightedBasisSet m q w,
        coeff p * (intBinomBasis c₀ p (x + k) (y + e_i) - intBinomBasis c₀ p x y) := by
    ext x y
    rw [hcoeff (x + k) (y + e_i), hcoeff x y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrew]
  refine InWeightedSpan.sum (weightedBasisSet m q w) _ fun p hp => ?_
  refine InWeightedSpan.smul (coeff p) ?_
  have hwt : q * p.1 + ∑ j, p.2 j < w := (mem_weightedBasisSet_iff hq).mp hp
  rcases p with ⟨r, ν⟩
  dsimp only at hwt
  obtain ⟨cx, hcx⟩ := intChoose_add_sub_eq_sum_lt k r
  cases hνi : ν i with
  | zero =>
    have hy_eq : ∀ y : Fin m → ℕ,
        (∏ j : Fin m, (Nat.choose ((y + e_i) j) (ν j) : ℤ)) =
          ∏ j : Fin m, (Nat.choose (y j) (ν j) : ℤ) := by
      intro y
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hνi]
      · simp [e_i, hji]
    have hdiff_eq :
        (fun x y => intBinomBasis c₀ (r, ν) (x + k) (y + e_i) - intBinomBasis c₀ (r, ν) x y) =
          fun x y => ∑ r' ∈ Finset.range r, cx r' * intBinomBasis c₀ (r', ν) x y := by
      ext x y
      dsimp only [intBinomBasis]
      rw [hy_eq y, show x + k + c₀ = (x + c₀) + k by omega, ← sub_mul, hcx (x + c₀),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r' _ => by ring
    rw [hdiff_eq]
    refine InWeightedSpan.sum (Finset.range r) _ fun r' hr' => ?_
    refine InWeightedSpan.smul (cx r') (InWeightedSpan.basis_mem hq c₀ ?_)
    dsimp only
    have hr'_lt : r' < r := Finset.mem_range.mp hr'
    have hq_step : q * r' + q ≤ q * r := by
      have : r' + 1 ≤ r := hr'_lt
      calc
        q * r' + q = q * (r' + 1) := by ring
        _ ≤ q * r := Nat.mul_le_mul_left q this
    omega
  | succ u =>
    let ν' : Fin m → ℕ := Function.update ν i u
    have hsum_ν' : ∑ j : Fin m, ν' j + 1 = ∑ j : Fin m, ν j := by
      have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ i)
      have herase : ∑ j ∈ Finset.univ.erase i, ν' j = ∑ j ∈ Finset.univ.erase i, ν j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [ν', hne]
      have hvi' : ν' i = u := Function.update_self i u ν
      omega
    have hy_eq : ∀ y : Fin m → ℕ,
        (∏ j : Fin m, (Nat.choose ((y + e_i) j) (ν j) : ℤ)) =
          (∏ j : Fin m, (Nat.choose (y j) (ν j) : ℤ)) +
            ∏ j : Fin m, (Nat.choose (y j) (ν' j) : ℤ) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => (Nat.choose (y j) (ν j) : ℤ)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => (Nat.choose (y j) (ν' j) : ℤ)) (Finset.mem_univ i)]
      have herase1 :
          ∏ j ∈ Finset.univ.erase i, (Nat.choose ((y + e_i) j) (ν j) : ℤ) =
            ∏ j ∈ Finset.univ.erase i, (Nat.choose (y j) (ν j) : ℤ) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [e_i, hne]
      have herase2 :
          ∏ j ∈ Finset.univ.erase i, (Nat.choose (y j) (ν' j) : ℤ) =
            ∏ j ∈ Finset.univ.erase i, (Nat.choose (y j) (ν j) : ℤ) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [ν', hne]
      rw [herase1, herase2]
      have hi_shift : (y + e_i) i = y i + 1 := by simp [e_i]
      have hvi' : ν' i = u := Function.update_self i u ν
      rw [hi_shift, hνi, hvi', Nat.choose_succ_succ (y i) u]
      push_cast
      ring
    have hdiff_eq :
        (fun x y => intBinomBasis c₀ (r, ν) (x + k) (y + e_i) - intBinomBasis c₀ (r, ν) x y) =
          fun x y =>
            intBinomBasis c₀ (r, ν') x y +
              ∑ r' ∈ Finset.range r,
                cx r' * (intBinomBasis c₀ (r', ν) x y + intBinomBasis c₀ (r', ν') x y) := by
      ext x y
      dsimp only [intBinomBasis]
      rw [hy_eq y]
      have hshift_x : intChoose (x + k + c₀) r =
          intChoose (x + c₀) r + ∑ r' ∈ Finset.range r, cx r' * intChoose (x + c₀) r' := by
        have := hcx (x + c₀)
        rw [show x + k + c₀ = (x + c₀) + k by omega]
        linarith
      rw [hshift_x]
      have hdist :
          (∑ r' ∈ Finset.range r, cx r' * intChoose (x + c₀) r') *
              ((∏ j, (Nat.choose (y j) (ν j) : ℤ)) + ∏ j, (Nat.choose (y j) (ν' j) : ℤ)) =
            ∑ r' ∈ Finset.range r,
              cx r' *
                (intChoose (x + c₀) r' * (∏ j, (Nat.choose (y j) (ν j) : ℤ)) +
                  intChoose (x + c₀) r' * (∏ j, (Nat.choose (y j) (ν' j) : ℤ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r' _ => by ring
      linarith
    rw [hdiff_eq]
    refine InWeightedSpan.add (InWeightedSpan.basis_mem hq c₀ (by dsimp only; omega)) ?_
    refine InWeightedSpan.sum (Finset.range r) _ fun r' hr' => ?_
    refine InWeightedSpan.smul (cx r') ?_
    have hr'_lt : r' < r := Finset.mem_range.mp hr'
    have hq_step : q * r' + q ≤ q * r := by
      have : r' + 1 ≤ r := hr'_lt
      calc
        q * r' + q = q * (r' + 1) := by ring
        _ ≤ q * r := Nat.mul_le_mul_left q this
    exact InWeightedSpan.add
      (InWeightedSpan.basis_mem hq c₀ (by dsimp only; omega))
      (InWeightedSpan.basis_mem hq c₀ (by dsimp only; omega))

/-- If `coeff` has at least one entry on `AIndex m q` nonzero modulo prime `q`, then there exists a
lattice point `(x_star, y_star)` in `Ω = {0 ≤ m * q * x + v · y}` where the weighted binomial sum
is nonzero modulo `q`. -/
lemma exists_omega_point_mod_prime_ne_zero {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) {coeff : (ℕ × (Fin m → ℕ)) → ℤ}
    (hnz : ∃ p ∈ AIndex m q, ((coeff p : ℤ) : ZMod q) ≠ 0) :
    ∃ (x_star : ℤ) (y_star : Fin m → ℕ),
      0 ≤ (m : ℤ) * (q : ℤ) * x_star + ∑ i : Fin m, v i * (y_star i : ℤ) ∧
      (((∑ p ∈ AIndex m q, coeff p * intBinomBasis (shiftC m q : ℤ) p x_star y_star : ℤ)) : ZMod q) ≠ 0 := by
  classical
  let S_nz := (AIndex m q).filter fun p => ((coeff p : ℤ) : ZMod q) ≠ 0
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨p, hp, hcp⟩ := hnz
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    Finset.exists_min_image S_nz (fun p => p.1 + ∑ i : Fin m, p.2 i) hS_ne
  rcases p₀ with ⟨r₀, ν₀⟩
  have hp₀_A : (r₀, ν₀) ∈ AIndex m q := (Finset.mem_filter.mp hp₀_mem).1
  have hp₀_nz : ((coeff (r₀, ν₀) : ℤ) : ZMod q) ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
  set D := paramD m q
  set base_x : ℤ := (r₀ : ℤ) - (shiftC m q : ℤ)
  set base_val : ℤ := (m : ℤ) * (q : ℤ) * base_x + ∑ i : Fin m, v i * (ν₀ i : ℤ)
  set t : ℕ := base_val.natAbs + 1
  set x_star : ℤ := base_x + (t : ℤ) * ((q ^ D : ℕ) : ℤ)
  have hmq_pos : (1 : ℤ) ≤ (m : ℤ) * (q : ℤ) * ((q ^ D : ℕ) : ℤ) := by
    have hq1 : 1 ≤ q := hq.pos
    have hqD : 1 ≤ q ^ D := Nat.one_le_pow D q hq1
    have hprod : 1 ≤ m * q * q ^ D := Nat.mul_pos (Nat.mul_pos hm hq1) hqD
    exact_mod_cast hprod
  have h_omega : 0 ≤ (m : ℤ) * (q : ℤ) * x_star + ∑ i : Fin m, v i * (ν₀ i : ℤ) := by
    have hrew : (m : ℤ) * (q : ℤ) * x_star + ∑ i : Fin m, v i * (ν₀ i : ℤ) =
        base_val + (t : ℤ) * ((m : ℤ) * (q : ℤ) * ((q ^ D : ℕ) : ℤ)) := by
      dsimp only [x_star, base_val]
      ring
    rw [hrew]
    have habs : -((base_val.natAbs : ℕ) : ℤ) ≤ base_val := by omega
    have ht_ge : ((base_val.natAbs : ℕ) : ℤ) ≤ (t : ℤ) * 1 := by
      dsimp only [t]
      push_cast
      omega
    have ht_mul : (t : ℤ) * 1 ≤ (t : ℤ) * ((m : ℤ) * (q : ℤ) * ((q ^ D : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hmq_pos (by positivity)
    linarith
  refine ⟨x_star, ν₀, h_omega, ?_⟩
  push_cast
  have hsum_reduce :
      ∑ p ∈ AIndex m q, ((coeff p : ℤ) : ZMod q) *
          ((intBinomBasis (shiftC m q : ℤ) p x_star ν₀ : ℤ) : ZMod q) =
        ((coeff (r₀, ν₀) : ℤ) : ZMod q) := by
    rw [Finset.sum_eq_single (r₀, ν₀)]
    · -- At p = (r₀, ν₀): intBinomBasis ≡ C(r₀, r₀) * ∏ C(ν₀ i, ν₀ i) = 1 (mod q)
      have hr₀_lt : r₀ < q ^ D := by
        have hwt : q * r₀ + ∑ i, ν₀ i < D := (mem_AIndex_iff hq.pos).mp hp₀_A
        have h1 : r₀ < D := by
          have : r₀ ≤ q * r₀ := Nat.le_mul_of_pos_left r₀ hq.pos
          omega
        have h2 : D < 2 ^ D := Nat.lt_two_pow_self
        have h3 : 2 ^ D ≤ q ^ D := Nat.pow_le_pow_left hq.two_le D
        omega
      have hx_shift : x_star + (shiftC m q : ℤ) = (r₀ : ℤ) + (t : ℤ) * ((q ^ D : ℕ) : ℤ) := by
        dsimp only [x_star, base_x]
        ring
      dsimp only [intBinomBasis]
      push_cast
      rw [hx_shift, intChoose_add_prime_pow_mod hq hr₀_lt (r₀ : ℤ) t, intChoose_ofNat]
      simp [Nat.choose_self]
    · -- At p ≠ (r₀, ν₀) in AIndex m q: either q ∣ coeff p or basis vanishes at (r₀, ν₀) mod q
      intro p hp hne
      by_cases hcp : ((coeff p : ℤ) : ZMod q) = 0
      · rw [hcp, zero_mul]
      · have hp_S : p ∈ S_nz := Finset.mem_filter.mpr ⟨hp, hcp⟩
        have hmin : r₀ + ∑ i, ν₀ i ≤ p.1 + ∑ i, p.2 i := hp₀_min p hp_S
        have hp_lt : p.1 < q ^ D := by
          have hwt : q * p.1 + ∑ i, p.2 i < D := (mem_AIndex_iff hq.pos).mp hp
          have h1 : p.1 < D := by
            have : p.1 ≤ q * p.1 := Nat.le_mul_of_pos_left p.1 hq.pos
            omega
          have h2 : D < 2 ^ D := Nat.lt_two_pow_self
          have h3 : 2 ^ D ≤ q ^ D := Nat.pow_le_pow_left hq.two_le D
          omega
        have hx_shift : x_star + (shiftC m q : ℤ) = (r₀ : ℤ) + (t : ℤ) * ((q ^ D : ℕ) : ℤ) := by
          dsimp only [x_star, base_x]
          ring
        dsimp only [intBinomBasis]
        push_cast
        rw [hx_shift, intChoose_add_prime_pow_mod hq hp_lt (r₀ : ℤ) t, intChoose_ofNat]
        -- Show either r₀ < p.1 or ∃ i, ν₀ i < p.2 i
        by_cases hr_gt : r₀ < p.1
        · rw [Nat.choose_eq_zero_of_lt hr_gt]
          simp
        · have hr_le : p.1 ≤ r₀ := not_lt.mp hr_gt
          have hex_i : ∃ i : Fin m, ν₀ i < p.2 i := by
            by_contra hall
            push Not at hall
            have hsum_le : ∑ i : Fin m, p.2 i ≤ ∑ i : Fin m, ν₀ i :=
              Finset.sum_le_sum fun i _ => hall i
            have hr_eq : p.1 = r₀ := by omega
            have hsum_eq : ∑ i : Fin m, p.2 i = ∑ i : Fin m, ν₀ i := by omega
            have hnu_eq : p.2 = ν₀ := by
              ext i
              by_contra hnei
              have hlt_i : p.2 i < ν₀ i := lt_of_le_of_ne (hall i) hnei
              have hstrict : ∑ j : Fin m, p.2 j < ∑ j : Fin m, ν₀ j :=
                Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt_i⟩
              omega
            apply hne
            ext1
            · exact hr_eq
            · exact hnu_eq
          obtain ⟨i₀, hi₀⟩ := hex_i
          have hprod_zero : (∏ i : Fin m, (Nat.choose (ν₀ i) (p.2 i) : ZMod q)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
          simp [hprod_zero]
    · intro hnot
      exact absurd hp₀_A hnot
  rw [hsum_reduce]
  exact hp₀_nz

/-! ## Section 3B: Dual-Space Difference Annihilation and Injectivity of Evaluation on `gridV` -/

/-- Shift-difference operator `Δ_U φ(j, y) = φ(j + m, y) - φ(j, y)` corresponding to `u^m - 1`. -/
def opU (m q : ℕ) (φ : ℕ → (Fin m → ℕ) → ZMod q) : ℕ → (Fin m → ℕ) → ZMod q :=
  fun j y => φ (j + m) y - φ j y

/-- Shift-difference operator `Δ_{H, i} φ(j, y) = φ(j + a_i, y + e_i) - φ(j, y)` corresponding
to `u^{a_i} T_i - 1`. -/
def opH {m : ℕ} (q : ℕ) (a : Fin m → ℕ) (i : Fin m)
    (φ : ℕ → (Fin m → ℕ) → ZMod q) : ℕ → (Fin m → ℕ) → ZMod q :=
  fun j y => φ (j + a i) (y + Pi.single i (1 : ℕ)) - φ j y

lemma opU_comm_opH {m q : ℕ} (a : Fin m → ℕ) (i : Fin m)
    (φ : ℕ → (Fin m → ℕ) → ZMod q) :
    opU m q (opH q a i φ) = opH q a i (opU m q φ) := by
  ext j y
  dsimp only [opU, opH]
  rw [show j + a i + m = j + m + a i by omega]
  ring

lemma opU_iterate_comm_opH {m q : ℕ} (a : Fin m → ℕ) (i : Fin m) (u : ℕ)
    (φ : ℕ → (Fin m → ℕ) → ZMod q) :
    (opU m q)^[u] (opH q a i φ) = opH q a i ((opU m q)^[u] φ) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, opU_comm_opH]

/-- Over `ZMod q` (`q` prime), iterating `opU m q` `q` times shifts `j` by `m * q`. -/
lemma opU_iterate_prime {m q : ℕ} (hq : q.Prime)
    (φ : ℕ → (Fin m → ℕ) → ZMod q) (j : ℕ) (y : Fin m → ℕ) :
    ((opU m q)^[q] φ) j y = φ (j + m * q) y - φ j y := by
  let f : ℤ → ZMod q := fun z => φ z.toNat y
  have hrel : ∀ (u k : ℕ), ((fwdDiffStep q (m : ℤ))^[u] f) (k : ℤ) = ((opU m q)^[u] φ) k y := by
    intro u
    induction u with
    | zero =>
      intro k; rfl
    | succ u ih =>
      intro k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [fwdDiffStep, opU]
      have hcast : (k : ℤ) + (m : ℤ) = ((k + m : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, ih (k + m), ih k]
  have hstep := shift_prime_mul_eq_add_iterate_fwdDiffStep hq (m : ℤ) f (j : ℤ)
  rw [hrel q j] at hstep
  have harg : (j : ℤ) + (q : ℤ) * (m : ℤ) = ((j + m * q : ℕ) : ℤ) := by
    push_cast; ring
  rw [harg] at hstep
  dsimp only [f] at hstep
  simp only [Int.toNat_natCast] at hstep
  exact eq_sub_of_add_eq' hstep.symm

/-- Inductive annihilation predicate `φ ∈ Ann(I^d)` where `I = (u^m - 1, {u^{a_i} T_i - 1}_i)`. -/
def AnnihilatedAtDepth {m : ℕ} (q : ℕ) (a : Fin m → ℕ) :
    ℕ → (ℕ → (Fin m → ℕ) → ZMod q) → Prop
  | 0, φ => ∀ j y, φ j y = 0
  | d + 1, φ =>
      AnnihilatedAtDepth q a d (opU m q φ) ∧
      ∀ i : Fin m, AnnihilatedAtDepth q a d (opH q a i φ)

lemma annihilatedAtDepth_zero_fn {m q : ℕ} (a : Fin m → ℕ) (d : ℕ) :
    AnnihilatedAtDepth q a d (fun _ _ => (0 : ZMod q)) := by
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    refine ⟨?_, fun _ => ?_⟩
    · have : opU m q (fun _ _ => (0 : ZMod q)) = fun _ _ => 0 := by ext; simp [opU]
      rw [this]; exact ih
    · have : ∀ i, opH q a i (fun _ _ => (0 : ZMod q)) = fun _ _ => 0 := fun i => by ext; simp [opH]
      rw [this]; exact ih

lemma annihilatedAtDepth_add {m q : ℕ} {a : Fin m → ℕ} {d : ℕ}
    {φ₁ φ₂ : ℕ → (Fin m → ℕ) → ZMod q}
    (h₁ : AnnihilatedAtDepth q a d φ₁) (h₂ : AnnihilatedAtDepth q a d φ₂) :
    AnnihilatedAtDepth q a d (fun j y => φ₁ j y + φ₂ j y) := by
  induction d generalizing φ₁ φ₂ with
  | zero =>
    intro j y
    dsimp only
    rw [h₁ j y, h₂ j y, add_zero]
  | succ d ih =>
    refine ⟨?_, fun i => ?_⟩
    · have : opU m q (fun j y => φ₁ j y + φ₂ j y) =
          fun j y => opU m q φ₁ j y + opU m q φ₂ j y := by
        ext j y; dsimp only [opU]; ring
      rw [this]
      exact ih h₁.1 h₂.1
    · have : opH q a i (fun j y => φ₁ j y + φ₂ j y) =
          fun j y => opH q a i φ₁ j y + opH q a i φ₂ j y := by
        ext j y; dsimp only [opH]; ring
      rw [this]
      exact ih (h₁.2 i) (h₂.2 i)

lemma annihilatedAtDepth_sub {m q : ℕ} {a : Fin m → ℕ} {d : ℕ}
    {φ₁ φ₂ : ℕ → (Fin m → ℕ) → ZMod q}
    (h₁ : AnnihilatedAtDepth q a d φ₁) (h₂ : AnnihilatedAtDepth q a d φ₂) :
    AnnihilatedAtDepth q a d (fun j y => φ₁ j y - φ₂ j y) := by
  induction d generalizing φ₁ φ₂ with
  | zero =>
    intro j y
    dsimp only
    rw [h₁ j y, h₂ j y, sub_zero]
  | succ d ih =>
    refine ⟨?_, fun i => ?_⟩
    · have : opU m q (fun j y => φ₁ j y - φ₂ j y) =
          fun j y => opU m q φ₁ j y - opU m q φ₂ j y := by
        ext j y; dsimp only [opU]; ring
      rw [this]
      exact ih h₁.1 h₂.1
    · have : opH q a i (fun j y => φ₁ j y - φ₂ j y) =
          fun j y => opH q a i φ₁ j y - opH q a i φ₂ j y := by
        ext j y; dsimp only [opH]; ring
      rw [this]
      exact ih (h₁.2 i) (h₂.2 i)

lemma annihilatedAtDepth_shift {m q : ℕ} {a : Fin m → ℕ} {d : ℕ}
    (dj : ℕ) (dy : Fin m → ℕ) {φ : ℕ → (Fin m → ℕ) → ZMod q}
    (h : AnnihilatedAtDepth q a d φ) :
    AnnihilatedAtDepth q a d (fun j y => φ (j + dj) (y + dy)) := by
  induction d generalizing φ with
  | zero =>
    intro j y
    exact h (j + dj) (y + dy)
  | succ d ih =>
    refine ⟨?_, fun i => ?_⟩
    · have : opU m q (fun j y => φ (j + dj) (y + dy)) =
          fun j y => opU m q φ (j + dj) (y + dy) := by
        ext j y
        dsimp only [opU]
        rw [show j + m + dj = j + dj + m by omega]
      rw [this]
      exact ih h.1
    · have : opH q a i (fun j y => φ (j + dj) (y + dy)) =
          fun j y => opH q a i φ (j + dj) (y + dy) := by
        ext j y
        dsimp only [opH]
        rw [show j + a i + dj = j + dj + a i by omega,
          show y + Pi.single i 1 + dy = y + dy + Pi.single i 1 by abel]
      rw [this]
      exact ih (h.2 i)

lemma annihilatedAtDepth_mul_step {m q : ℕ} {a : Fin m → ℕ} {d : ℕ}
    {φ : ℕ → (Fin m → ℕ) → ZMod q}
    (hU : AnnihilatedAtDepth q a d (opU m q φ)) (t : ℕ) :
    AnnihilatedAtDepth q a d (fun j y => φ (j + m * t) y - φ j y) := by
  induction t with
  | zero =>
    have : (fun j y => φ (j + m * 0) y - φ j y) = fun _ _ => 0 := by
      ext j y; simp
    rw [this]
    exact annihilatedAtDepth_zero_fn a d
  | succ t ih =>
    have hsplit : (fun j y => φ (j + m * (t + 1)) y - φ j y) =
        fun j y => opU m q φ (j + m * t) (y + 0) + (φ (j + m * t) y - φ j y) := by
      ext j y
      dsimp only [opU]
      rw [add_zero, show j + m * (t + 1) = j + m * t + m by ring]
      ring
    rw [hsplit]
    exact annihilatedAtDepth_add (annihilatedAtDepth_shift (m * t) 0 hU) ih

lemma annihilatedAtDepth_reduced_H {m q : ℕ} {a : Fin m → ℕ} {d : ℕ}
    {φ : ℕ → (Fin m → ℕ) → ZMod q} (hd : AnnihilatedAtDepth q a (d + 1) φ)
    (i : Fin m) {t : ℕ} (ha : a i = m * t + i.val) :
    AnnihilatedAtDepth q a d
      (fun j y => φ (j + i.val) (y + Pi.single i (1 : ℕ)) - φ j y) := by
  have hstep := annihilatedAtDepth_shift i.val (Pi.single i (1 : ℕ))
    (annihilatedAtDepth_mul_step hd.1 t)
  have hrew : (fun j y => φ (j + i.val) (y + Pi.single i (1 : ℕ)) - φ j y) =
      fun j y =>
        opH q a i φ j y -
          (φ ((j + i.val) + m * t) (y + Pi.single i (1 : ℕ)) -
            φ (j + i.val) (y + Pi.single i (1 : ℕ))) := by
    ext j y
    dsimp only [opH]
    rw [ha, show j + (m * t + i.val) = (j + i.val) + m * t by omega]
    ring
  rw [hrew]
  exact annihilatedAtDepth_sub (hd.2 i) hstep

/-- Dual-space ideal reduction: if `φ` is annihilated at depth `d` and vanishes on the small box
`{j < d, |y| ≤ d}`, then `φ` is identically zero. -/
lemma annihilatedAtDepth_eq_zero {m q : ℕ} (hm : 2 ≤ m) {a : Fin m → ℕ}
    (ha : ∀ i : Fin m, ∃ t : ℕ, a i = m * t + i.val) :
    ∀ (d : ℕ) {φ : ℕ → (Fin m → ℕ) → ZMod q},
      AnnihilatedAtDepth q a d φ →
      (∀ j < d, ∀ y : Fin m → ℕ, ∑ i : Fin m, y i ≤ d → φ j y = 0) →
      ∀ j y, φ j y = 0 := by
  intro d
  induction d with
  | zero =>
    intro φ h0 _
    exact h0
  | succ d ih =>
    intro φ hd1 hbox
    choose t ht using ha
    have hψ : ∀ i : Fin m,
        AnnihilatedAtDepth q a d
          (fun j y => φ (j + i.val) (y + Pi.single i (1 : ℕ)) - φ j y) :=
      fun i => annihilatedAtDepth_reduced_H hd1 i (ht i)
    let i₀ : Fin m := ⟨0, by omega⟩
    let i_last : Fin m := ⟨m - 1, by omega⟩
    have h_sum_single : ∀ (idx : Fin m) (y : Fin m → ℕ),
        ∑ r : Fin m, (y + (Pi.single idx (1 : ℕ) : Fin m → ℕ)) r = (∑ r : Fin m, y r) + 1 := by
      intro idx y
      have hpt : ∀ r : Fin m,
          (y + (Pi.single idx (1 : ℕ) : Fin m → ℕ)) r = y r + if r = idx then 1 else 0 := by
        intro r
        by_cases hr : r = idx
        · subst hr; simp
        · simp [hr]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp
    -- Generator 1: T_0 - 1
    have h0_eq : ∀ j y, φ j (y + Pi.single i₀ (1 : ℕ)) = φ j y := by
      have hη0_ann : AnnihilatedAtDepth q a d
          (fun j y => φ j (y + Pi.single i₀ (1 : ℕ)) - φ j y) := by
        simpa [i₀] using hψ i₀
      have hη0_zero := ih hη0_ann fun j hj y hy => by
        rw [hbox j (by omega) (y + Pi.single i₀ 1) (by rw [h_sum_single]; omega),
          hbox j (by omega) y (by omega), sub_zero]
      intro j y
      exact sub_eq_zero.mp (hη0_zero j y)
    -- Generator 2: u T_{k+1} - T_k for k + 1 < m
    have hstep_eq : ∀ (k : ℕ) (hk : k + 1 < m) (j : ℕ) (y : Fin m → ℕ),
        φ (j + 1) (y + Pi.single ⟨k + 1, hk⟩ (1 : ℕ)) =
          φ j (y + Pi.single ⟨k, by omega⟩ (1 : ℕ)) := by
      intro k hk
      let ik : Fin m := ⟨k, by omega⟩
      let ik1 : Fin m := ⟨k + 1, hk⟩
      have h_ann1 := annihilatedAtDepth_shift (m - k) 0 (hψ ik1)
      have h_ann2 := annihilatedAtDepth_shift (m - k) 0 (hψ ik)
      have h_ann3 := annihilatedAtDepth_shift 1 (Pi.single ik1 (1 : ℕ)) hd1.1
      have h_ann4 := annihilatedAtDepth_shift 0 (Pi.single ik (1 : ℕ)) hd1.1
      have hcomb := annihilatedAtDepth_add
        (annihilatedAtDepth_sub (annihilatedAtDepth_sub h_ann1 h_ann2) h_ann3) h_ann4
      have hrew :
          (fun j y =>
            (((φ ((j + (m - k)) + ik1.val) ((y + 0) + Pi.single ik1 1) - φ (j + (m - k)) (y + 0)) -
              (φ ((j + (m - k)) + ik.val) ((y + 0) + Pi.single ik 1) - φ (j + (m - k)) (y + 0))) -
              opU m q φ (j + 1) (y + Pi.single ik1 1)) +
              opU m q φ (j + 0) (y + Pi.single ik 1)) =
            fun j y => φ (j + 1) (y + Pi.single ik1 1) - φ j (y + Pi.single ik 1) := by
        ext j y
        dsimp only [opU, ik, ik1]
        rw [add_zero, add_zero,
          show (j + (m - k)) + (k + 1) = j + 1 + m by omega,
          show (j + (m - k)) + k = j + m by omega]
        ring
      rw [hrew] at hcomb
      have hη_zero := ih hcomb fun j hj y hy => by
        rw [hbox (j + 1) (by omega) (y + Pi.single ik1 1) (by rw [h_sum_single]; omega),
          hbox j (by omega) (y + Pi.single ik 1) (by rw [h_sum_single]; omega), sub_zero]
      intro j y
      exact sub_eq_zero.mp (hη_zero j y)
    -- Generator 3: u T_0 - T_{m-1}
    have hwrap_eq : ∀ (j : ℕ) (y : Fin m → ℕ),
        φ (j + 1) (y + (Pi.single i₀ (1 : ℕ) : Fin m → ℕ)) =
          φ j (y + (Pi.single i_last (1 : ℕ) : Fin m → ℕ)) := by
      have h_ann1 := annihilatedAtDepth_shift 1 (0 : Fin m → ℕ) (hψ i₀)
      have h_ann2 := annihilatedAtDepth_shift 1 (0 : Fin m → ℕ) (hψ i_last)
      have h_ann3 := annihilatedAtDepth_shift 0 (Pi.single i_last (1 : ℕ) : Fin m → ℕ) hd1.1
      have hcomb := annihilatedAtDepth_add (annihilatedAtDepth_sub h_ann1 h_ann2) h_ann3
      have hrew :
          (fun (j : ℕ) (y : Fin m → ℕ) =>
            ((φ ((j + 1) + i₀.val) ((y + 0) + (Pi.single i₀ (1 : ℕ) : Fin m → ℕ)) - φ (j + 1) (y + 0)) -
              (φ ((j + 1) + i_last.val) ((y + 0) + (Pi.single i_last (1 : ℕ) : Fin m → ℕ)) - φ (j + 1) (y + 0))) +
              opU m q φ (j + 0) (y + (Pi.single i_last (1 : ℕ) : Fin m → ℕ))) =
            fun j y => φ (j + 1) (y + (Pi.single i₀ (1 : ℕ) : Fin m → ℕ)) -
              φ j (y + (Pi.single i_last (1 : ℕ) : Fin m → ℕ)) := by
        ext j y
        dsimp only [opU, i₀, i_last]
        rw [add_zero, add_zero, add_zero, show (j + 1) + (m - 1) = j + m by omega]
        ring
      rw [hrew] at hcomb
      have hη_zero := ih hcomb fun j hj y hy => by
        rw [hbox (j + 1) (by omega) (y + Pi.single i₀ 1) (by rw [h_sum_single]; omega),
          hbox j (by omega) (y + Pi.single i_last 1) (by rw [h_sum_single]; omega), sub_zero]
      intro j y
      exact sub_eq_zero.mp (hη_zero j y)
    -- Backwards stripping of T_{m - s} into u^s
    have hstrip : ∀ (s : ℕ) (hs : 1 ≤ s ∧ s < m) (j : ℕ) (y : Fin m → ℕ),
        φ j (y + Pi.single ⟨m - s, by omega⟩ (1 : ℕ)) = φ (j + s) y := by
      intro s
      induction s with
      | zero =>
        intro hs; omega
      | succ s ihs =>
        intro hs j y
        cases s with
        | zero =>
          have hlast : (⟨m - (0 + 1), by omega⟩ : Fin m) = i_last := rfl
          rw [hlast, ← hwrap_eq j y, h0_eq (j + 1) y]
        | succ s =>
          have hk : (m - (s + 2)) + 1 < m := by omega
          have h1 := (hstep_eq (m - (s + 2)) hk j y).symm
          have hidx : (⟨(m - (s + 2)) + 1, hk⟩ : Fin m) = ⟨m - (s + 1), by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at h1
          rw [h1, ihs ⟨by omega, by omega⟩ (j + 1) y]
          rw [show j + 1 + (s + 1) = j + (s + 2) by omega]
    -- Periodicity of φ(-, 0) modulo m
    have hper : ∀ j : ℕ, φ (j + m) 0 = φ j 0 := by
      intro j
      have h1 := (hstrip (m - 1) ⟨by omega, by omega⟩ (j + 1) 0).symm
      have hidx : (⟨m - (m - 1), by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx, show j + 1 + (m - 1) = j + m by omega] at h1
      rw [h1, hstep_eq 0 (by omega) j 0, h0_eq j 0]
    have hbase_mod : ∀ r < m, φ r 0 = 0 := by
      intro r hr
      cases r with
      | zero =>
        exact hbox 0 (by omega) 0 (by simp)
      | succ r =>
        have h1 := (hstrip (r + 1) ⟨by omega, hr⟩ 0 0).symm
        rw [zero_add] at h1
        rw [h1]
        refine hbox 0 (by omega) _ ?_
        rw [h_sum_single]
        simp
    have hy_zero : ∀ j : ℕ, φ j 0 = 0 := by
      have hmul : ∀ (t r : ℕ), r < m → φ (r + m * t) 0 = 0 := by
        intro t
        induction t with
        | zero =>
          intro r hr; simpa using hbase_mod r hr
        | succ t iht =>
          intro r hr
          rw [show r + m * (t + 1) = (r + m * t) + m by ring, hper]
          exact iht r hr
      intro j
      have hdiv : j % m + m * (j / m) = j := Nat.mod_add_div j m
      rw [← hdiv]
      exact hmul (j / m) (j % m) (Nat.mod_lt j (by omega))
    -- Induction on ∑ i, y i
    have hall : ∀ (n : ℕ) (j : ℕ) (y : Fin m → ℕ), ∑ i : Fin m, y i = n → φ j y = 0 := by
      intro n
      induction n with
      | zero =>
        intro j y hn
        have hy_eq : y = 0 := by
          ext i
          exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hn i (Finset.mem_univ i)
        subst hy_eq
        exact hy_zero j
      | succ n ihn =>
        intro j y hn
        have hex_pos : ∃ i : Fin m, 0 < y i := by
          by_contra hall0
          push Not at hall0
          have hsum0 : ∑ i : Fin m, y i = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hall0 i)
          omega
        obtain ⟨i, hi_pos⟩ := hex_pos
        let y' : Fin m → ℕ := Function.update y i (y i - 1)
        have hy_split : y = y' + Pi.single i (1 : ℕ) := by
          ext r
          by_cases hri : r = i
          · subst hri; simp [y']; omega
          · simp [y', hri]
        have hy'_sum : ∑ r : Fin m, y' r = n := by
          have := h_sum_single i y'
          rw [← hy_split] at this
          omega
        rw [hy_split]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = i₀ := by ext; exact hi0
          rw [hi_eq, h0_eq j y']
          exact ihn j y' hy'_sum
        · have hs_bounds : 1 ≤ m - i.val ∧ m - i.val < m := ⟨by omega, by omega⟩
          have hi_eq : (⟨m - (m - i.val), by omega⟩ : Fin m) = i := by
            ext; dsimp only; omega
          rw [← hi_eq, hstrip (m - i.val) hs_bounds j y']
          exact ihn (j + (m - i.val)) y' hy'_sum
    intro j y
    exact hall (∑ i : Fin m, y i) j y rfl

/-- Dual-space functional `ℓ(u^j T^y) = F((j - v · y)/(m q), y) mod q` supported on `j ≡ v · y`. -/
def liftOmega {m : ℕ} (q : ℕ) (v : Fin m → ℤ) (F : ℤ → (Fin m → ℕ) → ℤ)
    (j : ℕ) (y : Fin m → ℕ) : ZMod q :=
  let M : ℤ := (m : ℤ) * (q : ℤ)
  let diff : ℤ := (j : ℤ) - ∑ i : Fin m, v i * (y i : ℤ)
  if diff % M = 0 then ((F (diff / M) y : ℤ) : ZMod q) else 0

lemma opU_iterate_prime_liftOmega {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) (F : ℤ → (Fin m → ℕ) → ℤ) :
    (opU m q)^[q] (liftOmega q v F) =
      liftOmega q v (fun x y => F (x + 1) y - F x y) := by
  ext j y
  rw [opU_iterate_prime hq]
  dsimp only [liftOmega]
  set M : ℤ := (m : ℤ) * (q : ℤ)
  have hM_pos : 0 < M := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hq.pos)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  set diff : ℤ := (j : ℤ) - ∑ i : Fin m, v i * (y i : ℤ)
  have hdiff' : ((j + m * q : ℕ) : ℤ) - ∑ i : Fin m, v i * (y i : ℤ) = diff + M := by
    dsimp only [diff, M]
    push_cast
    ring
  have hediv : (diff + M) / M = diff / M + 1 := by
    simpa using Int.add_mul_ediv_right diff 1 hM_ne
  rw [hdiff', Int.add_emod_right, hediv]
  split_ifs with hmod
  · push_cast; rfl
  · simp

lemma opH_liftOmega {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (v : Fin m → ℤ) (a : Fin m → ℕ)
    (ha : ∀ i : Fin m, (a i : ℤ) = v i + (m : ℤ) * (q : ℤ))
    (i : Fin m) (F : ℤ → (Fin m → ℕ) → ℤ) :
    opH q a i (liftOmega q v F) =
      liftOmega q v (fun x y => F (x + 1) (y + Pi.single i (1 : ℕ)) - F x y) := by
  ext j y
  dsimp only [opH, liftOmega]
  set M : ℤ := (m : ℤ) * (q : ℤ)
  have hM_pos : 0 < M := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hq)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  set diff : ℤ := (j : ℤ) - ∑ r : Fin m, v r * (y r : ℤ)
  let y1 : Fin m → ℕ := y + Pi.single i (1 : ℕ)
  change (if (((j + a i : ℕ) : ℤ) - ∑ r : Fin m, v r * (y1 r : ℤ)) % M = 0 then
      ((F ((((j + a i : ℕ) : ℤ) - ∑ r : Fin m, v r * (y1 r : ℤ)) / M) y1 : ℤ) : ZMod q)
    else 0) -
      (if diff % M = 0 then ((F (diff / M) y : ℤ) : ZMod q) else 0) =
    if diff % M = 0 then ((F (diff / M + 1) y1 - F (diff / M) y : ℤ) : ZMod q) else 0
  have hsum_shift :
      ∑ r : Fin m, v r * (y1 r : ℤ) = (∑ r : Fin m, v r * (y r : ℤ)) + v i := by
    have hpt : ∀ r : Fin m,
        v r * (y1 r : ℤ) = v r * (y r : ℤ) + if r = i then v i else 0 := by
      intro r
      by_cases hri : r = i
      · subst hri
        dsimp only [y1]
        simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, ↓reduceIte]
        ring
      · dsimp only [y1]
        simp [hri]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  have hdiff' : ((j + a i : ℕ) : ℤ) - ∑ r : Fin m, v r * (y1 r : ℤ) = diff + M := by
    rw [hsum_shift]
    push_cast
    rw [ha i]
    dsimp only [diff, M]
    ring
  have hediv : (diff + M) / M = diff / M + 1 := by
    simpa using Int.add_mul_ediv_right diff 1 hM_ne
  rw [hdiff', Int.add_emod_right, hediv]
  split_ifs with hmod
  · push_cast; rfl
  · simp

lemma annihilatedAtDepth_iterate_opU_liftOmega {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime)
    (v : Fin m → ℤ) (a : Fin m → ℕ)
    (ha : ∀ i : Fin m, (a i : ℤ) = v i + (m : ℤ) * (q : ℤ)) (c₀ : ℤ) :
    ∀ (d w u : ℕ) {F : ℤ → (Fin m → ℕ) → ℤ},
      u < q →
      w + (q - 1 - u) ≤ d →
      InWeightedSpan m q w c₀ F →
      AnnihilatedAtDepth q a d ((opU m q)^[u] (liftOmega q v F)) := by
  intro d
  induction d with
  | zero =>
    intro w u F hu hle hF
    have hw0 : w = 0 := by omega
    subst hw0
    have hzero := InWeightedSpan.eq_zero_of_zero hF
    have hlift0 : liftOmega q v F = fun _ _ => 0 := by
      ext j y; simp [liftOmega, hzero]
    rw [hlift0]
    have hit0 : ∀ k : ℕ, (opU m q)^[k] (fun _ _ => (0 : ZMod q)) = fun _ _ => 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk]
        ext; simp [opU]
    rw [hit0 u]
    exact annihilatedAtDepth_zero_fn a 0
  | succ d ih =>
    intro w u F hu hle hF
    cases w with
    | zero =>
      have hzero := InWeightedSpan.eq_zero_of_zero hF
      have hlift0 : liftOmega q v F = fun _ _ => 0 := by
        ext j y; simp [liftOmega, hzero]
      rw [hlift0]
      have hit0 : ∀ k : ℕ, (opU m q)^[k] (fun _ _ => (0 : ZMod q)) = fun _ _ => 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk]
          ext; simp [opU]
      rw [hit0 u]
      exact annihilatedAtDepth_zero_fn a (d + 1)
    | succ w =>
      refine ⟨?_, fun i => ?_⟩
      · rw [← Function.iterate_succ_apply' (opU m q) u]
        by_cases hu1 : u + 1 < q
        · exact ih (w + 1) (u + 1) hu1 (by omega) hF
        · have hu_eq : u.succ = q := by omega
          rw [hu_eq, opU_iterate_prime_liftOmega hm hq v F]
          have hF' := InWeightedSpan.diff_x hq.pos hF
          by_cases hwq : w + 1 ≤ q
          · have hsub0 : w + 1 - q = 0 := by omega
            rw [hsub0] at hF'
            have hzero := InWeightedSpan.eq_zero_of_zero hF'
            have hlift0 : liftOmega q v (fun x y => F (x + 1) y - F x y) = fun _ _ => 0 := by
              ext j y; simp [liftOmega, hzero]
            rw [hlift0]
            exact annihilatedAtDepth_zero_fn a d
          · simpa using ih (w + 1 - q) 0 hq.pos (by omega) hF'
      · rw [← opU_iterate_comm_opH a i u, opH_liftOmega hm hq.pos v a ha i F]
        have hFi := InWeightedSpan.diff_xy hq.pos 1 i hF
        simpa using ih w u hu (by omega) hFi

/-- Mod-`q` version of Lemma 2.1: if a `ℤ`-linear combination of `AIndex m q` binomial basis
polynomials vanishes modulo `q` on `gridV m q v`, then every coefficient vanishes modulo `q`. -/
lemma weighted_binomial_eval_eq_zero_mod_prime {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {coeff : (ℕ × (Fin m → ℕ)) → ℤ}
    (heval : ∀ s ∈ gridV m q v,
      (((∑ p ∈ AIndex m q, coeff p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : ℤ)) : ZMod q) = 0) :
    ∀ p ∈ AIndex m q, ((coeff p : ℤ) : ZMod q) = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x_star, y_star, h_omega, h_nz⟩ :=
    exists_omega_point_mod_prime_ne_zero (by omega : 1 ≤ m) hq v hnot
  let a : Fin m → ℕ := fun i => (v i + (m : ℤ) * (q : ℤ)).toNat
  have ha_cast : ∀ i : Fin m, (a i : ℤ) = v i + (m : ℤ) * (q : ℤ) := by
    intro i
    have hvi := hv i
    have habs := neg_le_abs (v i)
    have habs_nn := abs_nonneg (v i)
    have hnn : 0 ≤ v i + (m : ℤ) * (q : ℤ) := by linarith
    exact Int.toNat_of_nonneg hnn
  have ha_mod : ∀ i : Fin m, ∃ t : ℕ, a i = m * t + i.val := by
    intro i
    obtain ⟨n_i, hn_i⟩ := hv_mod i
    have h1 : (a i : ℤ) = (i.val : ℤ) + (m : ℤ) * (n_i + (q : ℤ)) := by
      rw [ha_cast i, hn_i]
      ring
    have ha_nn : (0 : ℤ) ≤ (a i : ℤ) := by positivity
    have hi_lt : (i.val : ℤ) < (m : ℤ) := by exact_mod_cast i.isLt
    have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
    have hnq_nn : 0 ≤ n_i + (q : ℤ) := by
      by_contra hneg
      have hle : n_i + (q : ℤ) ≤ -1 := by omega
      have hmul : (m : ℤ) * (n_i + (q : ℤ)) ≤ -(m : ℤ) := by nlinarith
      linarith
    refine ⟨(n_i + (q : ℤ)).toNat, ?_⟩
    have h2 : (((n_i + (q : ℤ)).toNat : ℕ) : ℤ) = n_i + (q : ℤ) := Int.toNat_of_nonneg hnq_nn
    suffices ((a i : ℕ) : ℤ) = ((m * (n_i + (q : ℤ)).toNat + i.val : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast
    rw [h2, h1]
    ring
  let F : ℤ → (Fin m → ℕ) → ℤ := fun x y =>
    ∑ p ∈ AIndex m q, coeff p * intBinomBasis (shiftC m q : ℤ) p x y
  have hF_span : InWeightedSpan m q (paramD m q) (shiftC m q : ℤ) F := by
    refine ⟨coeff, fun x y => ?_⟩
    rw [weightedBasisSet_paramD_eq_AIndex hq.pos]
  have hann : AnnihilatedAtDepth q a (paramK m q) (liftOmega q v F) := by
    have hK_eq : paramK m q = paramD m q + q := by
      dsimp only [paramK, paramD]; ring
    have := annihilatedAtDepth_iterate_opU_liftOmega (by omega : 1 ≤ m) hq v a ha_cast
      (shiftC m q : ℤ) (paramK m q) (paramD m q) 0 hq.pos (by omega) hF_span
    simpa using this
  have hbox : ∀ j < paramK m q, ∀ y : Fin m → ℕ, ∑ i : Fin m, y i ≤ paramK m q →
      liftOmega q v F j y = 0 := by
    intro j hj y hy
    dsimp only [liftOmega]
    set M : ℤ := (m : ℤ) * (q : ℤ)
    set diff : ℤ := (j : ℤ) - ∑ i : Fin m, v i * (y i : ℤ)
    split_ifs with hdiv
    · set x : ℤ := diff / M
      have hx_eq : M * x + ∑ i : Fin m, v i * (y i : ℤ) = (j : ℤ) := by
        have := Int.mul_ediv_add_emod diff M
        rw [hdiv, add_zero] at this
        dsimp only [x, diff] at this ⊢
        linarith
      have hmemV : (x, y) ∈ gridV m q v := by
        rw [mem_gridV_iff hm hq.two_le hv]
        refine ⟨hy, ?_, ?_⟩
        · change 0 ≤ M * x + ∑ i, v i * (y i : ℤ)
          rw [hx_eq]; positivity
        · change M * x + ∑ i, v i * (y i : ℤ) < (paramK m q : ℤ)
          rw [hx_eq]; exact_mod_cast hj
      exact heval (x, y) hmemV
    · rfl
  have hzero_all := annihilatedAtDepth_eq_zero hm ha_mod (paramK m q) hann hbox
  -- Evaluate liftOmega at j_star = (m * q * x_star + v · y_star).toNat to contradict h_nz
  set M : ℤ := (m : ℤ) * (q : ℤ)
  have hM_pos : 0 < M := mul_pos (by positivity) (by exact_mod_cast hq.pos)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  set val_star : ℤ := M * x_star + ∑ i : Fin m, v i * (y_star i : ℤ)
  let j_star : ℕ := val_star.toNat
  have hj_cast : (j_star : ℤ) = val_star := Int.toNat_of_nonneg h_omega
  have h_at_star := hzero_all j_star y_star
  dsimp only [liftOmega] at h_at_star
  have hdiff_star : (j_star : ℤ) - ∑ i : Fin m, v i * (y_star i : ℤ) = x_star * M := by
    rw [hj_cast]
    dsimp only [val_star]
    ring
  rw [hdiff_star, Int.mul_emod_left, Int.mul_ediv_cancel x_star hM_ne] at h_at_star
  simp only [↓reduceIte] at h_at_star
  exact h_nz h_at_star

/-- Lemma 2.1 over `ℤ`: evaluation on `gridV m q v` is injective on `ℤ`-linear combinations of
`AIndex m q` binomial basis polynomials. -/
theorem weighted_binomial_eval_eq_zero_int {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {coeff : (ℕ × (Fin m → ℕ)) → ℤ}
    (heval : ∀ s ∈ gridV m q v,
      ∑ p ∈ AIndex m q, coeff p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 = 0) :
    ∀ p ∈ AIndex m q, coeff p = 0 := by
  have hdescent : ∀ (bound : ℕ) (p₀ : ℕ × (Fin m → ℕ)) (c : (ℕ × (Fin m → ℕ)) → ℤ),
      p₀ ∈ AIndex m q →
      (c p₀).natAbs ≤ bound →
      (∀ s ∈ gridV m q v,
        ∑ p ∈ AIndex m q, c p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 = 0) →
      c p₀ = 0 := by
    intro bound
    induction bound with
    | zero =>
      intro p₀ c _ hle _
      exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
    | succ bound ih =>
      intro p₀ c hp₀ hle hc_eval
      by_cases hcz : c p₀ = 0
      · exact hcz
      · have hmod0 : ∀ p ∈ AIndex m q, ((c p : ℤ) : ZMod q) = 0 :=
          weighted_binomial_eval_eq_zero_mod_prime hm hq hv hv_mod fun s hs => by
            have := hc_eval s hs
            exact_mod_cast congrArg (fun z : ℤ => (z : ZMod q)) this
        have hdvd : ∀ p ∈ AIndex m q, (q : ℤ) ∣ c p := fun p hp =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (c p) q).mp (hmod0 p hp)
        let c' : (ℕ × (Fin m → ℕ)) → ℤ := fun p => c p / (q : ℤ)
        have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hc'_eval : ∀ s ∈ gridV m q v,
            ∑ p ∈ AIndex m q, c' p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 = 0 := by
          intro s hs
          have hmul : (q : ℤ) *
              ∑ p ∈ AIndex m q, c' p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 = 0 := by
            rw [Finset.mul_sum]
            have hcongr :
                ∑ p ∈ AIndex m q, (q : ℤ) * (c' p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2) =
                  ∑ p ∈ AIndex m q, c p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← mul_assoc, Int.mul_ediv_cancel' (hdvd p hp)]
            rw [hcongr, hc_eval s hs]
          exact (mul_eq_zero.mp hmul).resolve_left hq_ne
        have hp₀_eq : (q : ℤ) * c' p₀ = c p₀ := Int.mul_ediv_cancel' (hdvd p₀ hp₀)
        have hc'z : c' p₀ ≠ 0 := fun hz => by
          rw [hz, mul_zero] at hp₀_eq
          exact hcz hp₀_eq.symm
        have hlt_abs : (c' p₀).natAbs < (c p₀).natAbs := by
          have habs_eq : (c p₀).natAbs = q * (c' p₀).natAbs := by
            rw [← hp₀_eq, Int.natAbs_mul, Int.natAbs_natCast]
          have hpos : 0 < (c' p₀).natAbs := Int.natAbs_pos.mpr hc'z
          have hq2 : 2 ≤ q := hq.two_le
          nlinarith
        have hzero := ih p₀ c' hp₀ (by omega) hc'_eval
        exact absurd hzero hc'z
  intro p hp
  exact hdescent (coeff p).natAbs p coeff hp le_rfl heval

/-- Lemma 2.1 over `ℚ`: evaluation on `gridV m q v` is injective on `ℚ`-linear combinations of
`AIndex m q` binomial basis polynomials. -/
theorem weighted_binomial_eval_eq_zero_rat {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {coeff : (ℕ × (Fin m → ℕ)) → ℚ}
    (heval : ∀ s ∈ gridV m q v,
      ∑ p ∈ AIndex m q, coeff p * (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : ℚ) = 0) :
    ∀ p ∈ AIndex m q, coeff p = 0 := by
  let D_den : ℕ := ∏ p ∈ AIndex m q, (coeff p).den
  have hD_pos : 0 < D_den :=
    Finset.prod_pos fun p _ => (coeff p).pos
  have hD_ne : (D_den : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let int_coeff : (ℕ × (Fin m → ℕ)) → ℤ := fun p =>
    if h : p ∈ AIndex m q then
      (coeff p).num * ((∏ r ∈ (AIndex m q).erase p, (coeff r).den : ℕ) : ℤ)
    else 0
  have hcast_coeff : ∀ p ∈ AIndex m q, (int_coeff p : ℚ) = (D_den : ℚ) * coeff p := by
    intro p hp
    simp only [int_coeff, hp, ↓reduceDIte]
    have hprod_split : ((coeff p).den * ∏ r ∈ (AIndex m q).erase p, (coeff r).den) = D_den :=
      Finset.mul_prod_erase (AIndex m q) (fun r => (coeff r).den) hp
    calc
      (((coeff p).num * ((∏ r ∈ (AIndex m q).erase p, (coeff r).den : ℕ) : ℤ) : ℤ) : ℚ)
        = ((coeff p).num : ℚ) * ((∏ r ∈ (AIndex m q).erase p, (coeff r).den : ℕ) : ℚ) := by
          push_cast; rfl
      _ = (coeff p * ((coeff p).den : ℚ)) *
            ((∏ r ∈ (AIndex m q).erase p, (coeff r).den : ℕ) : ℚ) := by
          rw [Rat.mul_den_eq_num]
      _ = (((coeff p).den * ∏ r ∈ (AIndex m q).erase p, (coeff r).den : ℕ) : ℚ) * coeff p := by
          push_cast; ring
      _ = (D_den : ℚ) * coeff p := by rw [hprod_split]
  have hint_eval : ∀ s ∈ gridV m q v,
      ∑ p ∈ AIndex m q, int_coeff p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 = 0 := by
    intro s hs
    suffices ((∑ p ∈ AIndex m q, int_coeff p * intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : ℤ) : ℚ) = 0 by
      exact_mod_cast this
    push_cast
    have hcongr :
        ∑ p ∈ AIndex m q, (int_coeff p : ℚ) * (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : ℚ) =
          (D_den : ℚ) *
            ∑ p ∈ AIndex m q, coeff p * (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hcast_coeff p hp, mul_assoc]
    rw [hcongr, heval s hs, mul_zero]
  have hint_zero := weighted_binomial_eval_eq_zero_int hm hq hv hv_mod hint_eval
  intro p hp
  have h1 : (D_den : ℚ) * coeff p = 0 := by
    rw [← hcast_coeff p hp, hint_zero p hp, Int.cast_zero]
  exact (mul_eq_zero.mp h1).resolve_left hD_ne

/-! ## Section 4: Non-Singular Minor Selection, Field Lifting, and Pasten Matrix Independence -/

/-- Gaussian elimination minor selection for `Fin n` rows over any field `F`. -/
lemma exists_submatrix_det_ne_zero_fin {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {F : Type*} [Field F] (M : Matrix (Fin n) C F)
    (h : ∀ u : Fin n → F, M.vecMul u = 0 → u = 0) :
    ∃ colSel : Fin n → C, (M.submatrix id colSel).det ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ n ih =>
    have hex_c : ∃ c₀ : C, M 0 c₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      let u₀ : Fin (n + 1) → F := Pi.single 0 1
      have hvm : M.vecMul u₀ = 0 := by
        ext c
        change ∑ x : Fin (n + 1), u₀ x * M x c = 0
        rw [Fin.sum_univ_succ]
        simp [u₀, hall c]
      have hu0 := congr_fun (h u₀ hvm) 0
      simp [u₀] at hu0
    obtain ⟨c₀, hc₀⟩ := hex_c
    let M' : Matrix (Fin n) C F := Matrix.of fun i c => M i.succ c - (M i.succ c₀ / M 0 c₀) * M 0 c
    have hM' : ∀ v : Fin n → F, M'.vecMul v = 0 → v = 0 := by
      intro v hv
      let u : Fin (n + 1) → F :=
        Fin.cases (-(∑ i : Fin n, v i * (M i.succ c₀ / M 0 c₀))) v
      have hu_vm : M.vecMul u = 0 := by
        ext c
        have hvc := congr_fun hv c
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fin.sum_univ_succ] at hvc ⊢
        have hu0_val : u 0 = -(∑ i : Fin n, v i * (M i.succ c₀ / M 0 c₀)) := rfl
        have hus_val : (∑ i : Fin n, u i.succ * M i.succ c) = ∑ i : Fin n, v i * M i.succ c := rfl
        have hm'_val : (∑ i : Fin n, v i * M' i c) =
            ∑ i : Fin n, v i * (M i.succ c - (M i.succ c₀ / M 0 c₀) * M 0 c) := rfl
        rw [hu0_val, hus_val]
        rw [hm'_val] at hvc
        have h1 : (∑ i : Fin n, v i * (M i.succ c₀ / M 0 c₀)) * M 0 c =
            ∑ i : Fin n, v i * ((M i.succ c₀ / M 0 c₀) * M 0 c) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i : Fin n, v i * (M i.succ c - (M i.succ c₀ / M 0 c₀) * M 0 c) =
            (∑ i : Fin n, v i * M i.succ c) -
              ∑ i : Fin n, v i * ((M i.succ c₀ / M 0 c₀) * M 0 c) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [← h1] at h2
        have hident :
            -(∑ i : Fin n, v i * (M i.succ c₀ / M 0 c₀)) * M 0 c +
                ∑ i : Fin n, v i * M i.succ c =
              ∑ i : Fin n, v i * (M i.succ c - (M i.succ c₀ / M 0 c₀) * M 0 c) := by
          rw [h2]; ring
        rw [hident]
        exact hvc
      have hu0 := h u hu_vm
      ext i
      exact congr_fun hu0 i.succ
    obtain ⟨colSel', hdet'⟩ := ih M' hM'
    let colSel : Fin (n + 1) → C := Fin.cases c₀ colSel'
    refine ⟨colSel, ?_⟩
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) F := M.submatrix id colSel
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun r s =>
      Fin.cases (Fin.cases (1 : F) (fun _ => 0) s)
        (fun i => Fin.cases (-(M i.succ c₀ / M 0 c₀)) (fun j => if i = j then 1 else 0) s) r
    have hL_det : L.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail :
          ∑ i : Fin n, (-1 : F) ^ (i.succ : ℕ) * Lᵀ i.succ 0 *
              (Lᵀ.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : Lᵀ i.succ 0 = 0 := rfl
        rw [h0, mul_zero, zero_mul]
      have hsub1 : Lᵀ.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
          (1 : Matrix (Fin n) (Fin n) F) := by
        ext i j
        simp [L, Matrix.one_apply, eq_comm]
      rw [htail, add_zero, hsub1, Matrix.det_one]
      have h00_L : Lᵀ 0 0 = 1 := rfl
      rw [h00_L]
      simp
    have hLA_det : (L * A).det = M 0 c₀ * (M'.submatrix id colSel').det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have h00 : (L * A) 0 0 = M 0 c₀ := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L, A, colSel]
      have hcol0 : ∀ i : Fin n, (L * A) i.succ 0 = 0 := by
        intro i
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have hsum_i :
            ∑ x : Fin n, L i.succ x.succ * A x.succ 0 = M i.succ c₀ := by
          simp [L, A, colSel]
        have hfirst : L i.succ 0 * A 0 0 = -(M i.succ c₀ / M 0 c₀) * M 0 c₀ := rfl
        rw [hsum_i, hfirst, neg_mul, div_mul_cancel₀ _ hc₀, neg_add_cancel]
      have htail :
          ∑ i : Fin n, (-1 : F) ^ (i.succ : ℕ) * (L * A) i.succ 0 *
              ((L * A).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hcol0 i, mul_zero, zero_mul]
      have hsub :
          (L * A).submatrix (0 : Fin (n + 1)).succAbove Fin.succ = M'.submatrix id colSel' := by
        ext i j
        change (L * A) i.succ j.succ = M' i (colSel' j)
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have hsum_i :
            ∑ x : Fin n, L i.succ x.succ * A x.succ j.succ = M i.succ (colSel' j) := by
          simp [L, A, colSel]
        have hfirst : L i.succ 0 * A 0 j.succ = -(M i.succ c₀ / M 0 c₀) * M 0 (colSel' j) := rfl
        rw [hsum_i, hfirst]
        change -(M i.succ c₀ / M 0 c₀) * M 0 (colSel' j) + M i.succ (colSel' j) =
          M i.succ (colSel' j) - (M i.succ c₀ / M 0 c₀) * M 0 (colSel' j)
        ring
      rw [htail, add_zero, h00, hsub]
      simp
    have hA_eq : A.det = M 0 c₀ * (M'.submatrix id colSel').det := by
      rw [← hLA_det, Matrix.det_mul, hL_det, one_mul]
    change A.det ≠ 0
    rw [hA_eq]
    exact mul_ne_zero hc₀ hdet'

/-- Every row-independent matrix over a field `F` admits an injective column selection whose square
submatrix has nonzero determinant. -/
theorem exists_submatrix_det_ne_zero_of_vecMul_injective
    {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {F : Type*} [Field F] (M : Matrix R C F)
    (h : ∀ u : R → F, M.vecMul u = 0 → u = 0) :
    ∃ colSel : R → C, Function.Injective colSel ∧ (M.submatrix id colSel).det ≠ 0 := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let M₀ : Matrix (Fin (Fintype.card R)) C F := M.submatrix e.symm id
  have hM₀ : ∀ u : Fin (Fintype.card R) → F, M₀.vecMul u = 0 → u = 0 := by
    intro u hu
    have hMu : M.vecMul (u ∘ e) = 0 := by
      ext c
      have huc : ∑ i : Fin (Fintype.card R), u i * M (e.symm i) c = 0 := congr_fun hu c
      change ∑ x : R, u (e x) * M x c = 0
      have hcomp :
          ∑ x : R, u (e x) * M x c =
            ∑ i : Fin (Fintype.card R), u i * M (e.symm i) c := by
        rw [← Equiv.sum_comp e (fun i => u i * M (e.symm i) c)]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
      rw [hcomp, huc]
    have hue := h (u ∘ e) hMu
    ext i
    have := congr_fun hue (e.symm i)
    simpa using this
  obtain ⟨colSel₀, hdet₀⟩ := exists_submatrix_det_ne_zero_fin M₀ hM₀
  let colSel : R → C := colSel₀ ∘ e
  have hdet : (M.submatrix id colSel).det ≠ 0 := by
    have hreindex : Matrix.reindex e e (M.submatrix id colSel) = M₀.submatrix id colSel₀ := by
      ext i j
      simp [M₀, colSel]
    rw [← Matrix.det_reindex_self e (M.submatrix id colSel), hreindex]
    exact hdet₀
  have hinj : Function.Injective colSel := by
    intro r₁ r₂ heq
    by_contra hne
    have hzero : (M.submatrix id colSel).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun k => by simp [heq]
    exact hdet hzero
  exact ⟨colSel, hinj, hdet⟩

/-- Lemma 2.1 over any characteristic-zero field `K`: evaluation on `gridV m q v` is injective on
`K`-linear combinations of `AIndex m q` binomial basis polynomials. -/
theorem weighted_binomial_eval_eq_zero {K : Type*} [Field K] [CharZero K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {coeff : (ℕ × (Fin m → ℕ)) → K}
    (heval : ∀ s ∈ gridV m q v,
      ∑ p ∈ AIndex m q, coeff p * (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : K) = 0) :
    ∀ p ∈ AIndex m q, coeff p = 0 := by
  classical
  let R_type := {p // p ∈ AIndex m q}
  let C_type := {s // s ∈ gridV m q v}
  let M_rat : Matrix R_type C_type ℚ := Matrix.of fun p s =>
    (intBinomBasis (shiftC m q : ℤ) p.1 s.1.1 s.1.2 : ℚ)
  have hM_rat : ∀ u : R_type → ℚ, M_rat.vecMul u = 0 → u = 0 := by
    intro u hu
    let c_rat : (ℕ × (Fin m → ℕ)) → ℚ := fun p =>
      if hp : p ∈ AIndex m q then u ⟨p, hp⟩ else 0
    have hc_eval : ∀ s ∈ gridV m q v,
        ∑ p ∈ AIndex m q, c_rat p * (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : ℚ) = 0 := by
      intro s hs
      have hus : ∑ p : R_type, u p * M_rat p ⟨s, hs⟩ = 0 := congr_fun hu ⟨s, hs⟩
      rw [← Finset.sum_attach (AIndex m q)]
      have hcongr :
          ∑ p ∈ (AIndex m q).attach,
              c_rat p.1 * (intBinomBasis (shiftC m q : ℤ) p.1 s.1 s.2 : ℚ) =
            ∑ p : R_type, u p * M_rat p ⟨s, hs⟩ := by
        change _ = ∑ p ∈ (AIndex m q).attach, u p * M_rat p ⟨s, hs⟩
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [c_rat, M_rat, p.2]
      rw [hcongr, hus]
    have hc0 := weighted_binomial_eval_eq_zero_rat hm hq hv hv_mod hc_eval
    ext p
    have := hc0 p.1 p.2
    simpa [c_rat, p.2] using this
  obtain ⟨colSel, _, hdet_rat⟩ := exists_submatrix_det_ne_zero_of_vecMul_injective M_rat hM_rat
  let Sq_rat : Matrix R_type R_type ℚ := M_rat.submatrix id colSel
  let Sq_K : Matrix R_type R_type K := Sq_rat.map (Rat.castHom K)
  have hdet_K : Sq_K.det ≠ 0 := by
    have hmap : Sq_K.det = (Sq_rat.det : K) := by
      simpa [Sq_K] using ((Rat.castHom K).map_det Sq_rat).symm
    rw [hmap]
    exact Rat.cast_ne_zero.mpr hdet_rat
  let u_K : R_type → K := fun p => coeff p.1
  have hmul0 : Sq_Kᵀ.mulVec u_K = 0 := by
    ext j
    change ∑ p : R_type, Sq_Kᵀ j p * u_K p = 0
    have hcongr :
        ∑ p : R_type, Sq_Kᵀ j p * u_K p =
          ∑ p ∈ AIndex m q, coeff p * (intBinomBasis (shiftC m q : ℤ) p (colSel j).1.1 (colSel j).1.2 : K) := by
      rw [← Finset.sum_attach (AIndex m q)]
      change ∑ p ∈ (AIndex m q).attach, Sq_Kᵀ j p * u_K p = _
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Sq_K, Sq_rat, M_rat, u_K, mul_comm]
    rw [hcongr]
    exact heval (colSel j).1 (colSel j).2
  have hadj := congrArg (Sq_Kᵀ.adjugate.mulVec) hmul0
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose] at hadj
  intro p hp
  have hp_eq := congr_fun hadj ⟨p, hp⟩
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, u_K] at hp_eq
  exact (mul_eq_zero.mp hp_eq).resolve_left hdet_K

/-- Row index type `(AIndex m q) ⊕ (CIndex m q)` of Pasten's interpolation matrix. -/
abbrev PastenRow (m q : ℕ) : Type :=
  {p // p ∈ AIndex m q} ⊕ {β // β ∈ CIndex m q}

/-- Column index type `gridS m q v` of Pasten's interpolation matrix. -/
abbrev PastenCol (m q : ℕ) (v : Fin m → ℤ) : Type :=
  {s // s ∈ gridS m q v}

/-- Top-block binomial entry `A_{r, ν}(s) = C(n(s), r) * ∏_i C(s.2_i, ν_i)`. -/
def pastenRowA {K : Type*} [CommRing K] (m q : ℕ)
    (p : ℕ × (Fin m → ℕ)) (s : ℤ × (Fin m → ℕ)) : K :=
  (Nat.choose (shiftedX m q s) p.1 : K) * ∏ i : Fin m, (Nat.choose (s.2 i) (p.2 i) : K)

lemma pastenRowA_eq_intBinomBasis {K : Type*} [CommRing K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (p : ℕ × (Fin m → ℕ)) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ gridS m q v) :
    pastenRowA m q p s = (intBinomBasis (shiftC m q : ℤ) p s.1 s.2 : K) := by
  have htoNat := (gridS_bounds hm hq hv hs).2.2.1
  dsimp only [pastenRowA, intBinomBasis]
  rw [← htoNat, intChoose_ofNat]
  push_cast
  rfl

/-- Bottom-block auxiliary entry
`C_β(s) = z̃^{n(s)} * ϖ^y * C(y, β) * ρ_*^{K₀ - |y|} * ρ^{y - β}` (automatically `0` unless `β ≤ y`). -/
def pastenRowC {K : Type*} [CommRing K] (m q : ℕ)
    (z_tilde : K) (ϖ : Fin m → K) (ρ_star : K) (ρ : Fin m → K)
    (β : Fin m → ℕ) (s : ℤ × (Fin m → ℕ)) : K :=
  z_tilde ^ shiftedX m q s *
    (∏ i : Fin m, ϖ i ^ s.2 i) *
    (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) *
    ρ_star ^ (paramK m q - ∑ i : Fin m, s.2 i) *
    (∏ i : Fin m, ρ i ^ (s.2 i - β i))

/-- Pasten's `(N₀ + N₁) × |S|` interpolation matrix over `K`. -/
def pastenMatrix {K : Type*} [CommRing K] (m q : ℕ) (v : Fin m → ℤ)
    (z_tilde : K) (ϖ : Fin m → K) (ρ_star : K) (ρ : Fin m → K) :
    Matrix (PastenRow m q) (PastenCol m q v) K :=
  Matrix.of fun row col =>
    match row with
    | Sum.inl p => pastenRowA m q p.1 col.1
    | Sum.inr β => pastenRowC m q z_tilde ϖ ρ_star ρ β.1 col.1

lemma pastenRowC_eq_mul_f {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (z_tilde : K) (ϖ : Fin m → K) {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    {ρ : Fin m → K} (hρ : ∀ i : Fin m, ρ i ≠ 0)
    (β : Fin m → ℕ) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ gridS m q v) :
    pastenRowC m q z_tilde ϖ ρ_star ρ β s =
      z_tilde ^ shiftedX m q s *
        (∏ i : Fin m, (ρ i * ϖ i / ρ_star) ^ s.2 i) *
        (ρ_star ^ paramK m q * ∏ i : Fin m, (ρ i ^ β i)⁻¹) *
        (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) := by
  by_cases hle : ∀ i : Fin m, β i ≤ s.2 i
  · have hy_le : ∑ i : Fin m, s.2 i ≤ paramK m q := (gridS_bounds hm hq hv hs).1
    have hK_split :
        ρ_star ^ paramK m q =
          ρ_star ^ (paramK m q - ∑ i : Fin m, s.2 i) * ∏ i : Fin m, ρ_star ^ s.2 i := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hy_le]
    have hf_prod :
        (∏ i : Fin m, (ρ i * ϖ i / ρ_star) ^ s.2 i) * (∏ i : Fin m, ρ_star ^ s.2 i) =
          (∏ i : Fin m, ρ i ^ s.2 i) * (∏ i : Fin m, ϖ i ^ s.2 i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, div_mul_cancel₀ _ hρ_star, mul_pow]
    have hρ_sub :
        (∏ i : Fin m, ρ i ^ s.2 i) * (∏ i : Fin m, (ρ i ^ β i)⁻¹) =
          ∏ i : Fin m, ρ i ^ (s.2 i - β i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hadd : s.2 i = (s.2 i - β i) + β i := (Nat.sub_add_cancel (hle i)).symm
      conv_lhs => rw [hadd, pow_add]
      exact mul_inv_cancel_right₀ (pow_ne_zero (β i) (hρ i)) _
    dsimp only [pastenRowC]
    calc
      z_tilde ^ shiftedX m q s * (∏ i, ϖ i ^ s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
          ρ_star ^ (paramK m q - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))
        = z_tilde ^ shiftedX m q s *
            (((∏ i, ρ i ^ s.2 i) * (∏ i, (ρ i ^ β i)⁻¹)) * (∏ i, ϖ i ^ s.2 i)) *
            ρ_star ^ (paramK m q - ∑ i, s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          rw [hρ_sub]; ring
      _ = z_tilde ^ shiftedX m q s *
            (((∏ i, ρ i ^ s.2 i) * (∏ i, ϖ i ^ s.2 i)) * (∏ i, (ρ i ^ β i)⁻¹)) *
            ρ_star ^ (paramK m q - ∑ i, s.2 i) * (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          ring
      _ = z_tilde ^ shiftedX m q s *
            ((∏ i, (ρ i * ϖ i / ρ_star) ^ s.2 i) *
              (ρ_star ^ (paramK m q - ∑ i, s.2 i) * ∏ i, ρ_star ^ s.2 i) *
              (∏ i, (ρ i ^ β i)⁻¹)) *
            (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          rw [← hf_prod]; ring
      _ = z_tilde ^ shiftedX m q s *
            (∏ i, (ρ i * ϖ i / ρ_star) ^ s.2 i) *
            (ρ_star ^ paramK m q * ∏ i, (ρ i ^ β i)⁻¹) *
            (∏ i, (Nat.choose (s.2 i) (β i) : K)) := by
          rw [← hK_split]; ring
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hch0 : (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
    dsimp only [pastenRowC]
    rw [hch0]
    ring

/-- Joint linear independence of all `N₀ + N₁` rows of `pastenMatrix` on `gridS m q v`. -/
theorem pastenMatrix_vecMul_eq_zero {K : Type*} [Field K] [CharZero K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (hz1 : z_tilde ≠ 1)
    {ϖ : Fin m → K} (hϖ : ∀ i : Fin m, ϖ i ≠ 0)
    {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    {ρ : Fin m → K} (hρ : ∀ i : Fin m, ρ i ≠ 0)
    {u : PastenRow m q → K}
    (hu : (pastenMatrix m q v z_tilde ϖ ρ_star ρ).vecMul u = 0) :
    u = 0 := by
  classical
  let c₀ : ℤ := (shiftC m q : ℤ)
  let lamA : (ℕ × (Fin m → ℕ)) → K := fun p =>
    if hp : p ∈ AIndex m q then u (Sum.inl ⟨p, hp⟩) else 0
  let lamC : (Fin m → ℕ) → K := fun β =>
    if hβ : β ∈ CIndex m q then u (Sum.inr ⟨β, hβ⟩) else 0
  let muC : (Fin m → ℕ) → K := fun β =>
    lamC β * (ρ_star ^ paramK m q * ∏ i : Fin m, (ρ i ^ β i)⁻¹)
  let f : Fin m → K := fun i => ρ i * ϖ i / ρ_star
  let P : ℤ → (Fin m → ℕ) → K := fun x y =>
    ∑ p ∈ AIndex m q, lamA p * (intBinomBasis c₀ p x y : K)
  let G : (Fin m → ℕ) → K := fun y =>
    ∑ β ∈ CIndex m q, muC β * (∏ i : Fin m, (Nat.choose (y i) (β i) : K))
  have hrelS : ∀ s ∈ gridS m q v,
      P s.1 s.2 + z_tilde ^ shiftedX m q s * (∏ i : Fin m, f i ^ s.2 i) * G s.2 = 0 := by
    intro s hs
    have hus : ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).vecMul u) ⟨s, hs⟩ = 0 :=
      congr_fun hu ⟨s, hs⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, pastenMatrix, Matrix.of_apply] at hus
    have hA_eq :
        ∑ p : {p // p ∈ AIndex m q}, u (Sum.inl p) * pastenRowA m q p.1 s = P s.1 s.2 := by
      dsimp only [P]
      rw [← Finset.sum_attach (AIndex m q)]
      simp only [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pastenRowA_eq_intBinomBasis hm hq.two_le hv p.1 hs]
      simp [lamA, c₀, p.2]
    have hC_eq :
        ∑ β : {β // β ∈ CIndex m q},
            u (Sum.inr β) * pastenRowC m q z_tilde ϖ ρ_star ρ β.1 s =
          z_tilde ^ shiftedX m q s * (∏ i : Fin m, f i ^ s.2 i) * G s.2 := by
      dsimp only [G]
      rw [Finset.mul_sum, ← Finset.sum_attach (CIndex m q)]
      simp only [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [pastenRowC_eq_mul_f hm hq.two_le hv z_tilde ϖ hρ_star hρ β.1 hs]
      dsimp only [muC, lamC, f]
      simp only [β.2, ↓reduceDIte]
      ring
    rw [← hA_eq, ← hC_eq, hus]
  -- Compare s = (x, y) and s' = (x + 1, y) for (x, y) ∈ gridV m q v
  have hP_diff : ∀ s ∈ gridV m q v, P (s.1 + 1) s.2 - z_tilde * P s.1 s.2 = 0 := by
    intro s hsV
    have hs1 : s ∈ gridS m q v := Finset.mem_union_left _ hsV
    have hs2 : (s.1 + 1, s.2) ∈ gridS m q v :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hsV, rfl⟩)
    have hn_succ : shiftedX m q (s.1 + 1, s.2) = shiftedX m q s + 1 := by
      have h1 := (gridS_bounds hm hq.two_le hv hs1).2.2.1
      have h2 := (gridS_bounds hm hq.two_le hv hs2).2.2.1
      dsimp only at h2
      suffices ((shiftedX m q (s.1 + 1, s.2) : ℕ) : ℤ) = ((shiftedX m q s + 1 : ℕ) : ℤ) by
        exact_mod_cast this
      push_cast
      omega
    have eq1 := hrelS s hs1
    have eq2 := hrelS (s.1 + 1, s.2) hs2
    dsimp only at eq2
    rw [hn_succ, pow_succ] at eq2
    calc
      P (s.1 + 1) s.2 - z_tilde * P s.1 s.2
        = (P (s.1 + 1) s.2 + (z_tilde ^ shiftedX m q s * z_tilde) * (∏ i, f i ^ s.2 i) * G s.2) -
            z_tilde * (P s.1 s.2 + z_tilde ^ shiftedX m q s * (∏ i, f i ^ s.2 i) * G s.2) := by
          ring
      _ = 0 - z_tilde * 0 := by rw [eq2, eq1]
      _ = 0 := by ring
  -- Express P(x + 1, y) - z_tilde * P(x, y) in the binomial basis over AIndex m q
  have hshift_basis : ∀ x y,
      P (x + 1) y - z_tilde * P x y =
        ∑ p ∈ AIndex m q,
          ((1 - z_tilde) * lamA p + lamA (p.1 + 1, p.2)) * (intBinomBasis c₀ p x y : K) := by
    intro x y
    have hstep_sum :
        ∑ p ∈ AIndex m q, lamA p * ((intBinomBasis c₀ p (x + 1) y : K) - (intBinomBasis c₀ p x y : K)) =
          ∑ p ∈ AIndex m q, lamA (p.1 + 1, p.2) * (intBinomBasis c₀ p x y : K) := by
      let A_pos := (AIndex m q).filter fun p => 0 < p.1
      have hsplit :
          ∑ p ∈ AIndex m q, lamA p * ((intBinomBasis c₀ p (x + 1) y : K) - (intBinomBasis c₀ p x y : K)) =
            ∑ p ∈ A_pos, lamA p * ((intBinomBasis c₀ p (x + 1) y : K) - (intBinomBasis c₀ p x y : K)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        have hp0 : p.1 = 0 := by
          simp only [A_pos, Finset.mem_filter, hp, true_and, not_lt, Nat.le_zero] at hnot
          exact hnot
        rcases p with ⟨r, ν⟩
        dsimp only at hp0
        subst hp0
        simp [intBinomBasis]
      let A_low := (AIndex m q).filter fun p => (p.1 + 1, p.2) ∈ AIndex m q
      have hsplit_rhs :
          ∑ p ∈ AIndex m q, lamA (p.1 + 1, p.2) * (intBinomBasis c₀ p x y : K) =
            ∑ p ∈ A_low, lamA (p.1 + 1, p.2) * (intBinomBasis c₀ p x y : K) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        have hnotA : (p.1 + 1, p.2) ∉ AIndex m q := by
          simp only [A_low, Finset.mem_filter, hp, true_and] at hnot
          exact hnot
        simp [lamA, hnotA]
      rw [hsplit, hsplit_rhs]
      refine Finset.sum_bij'
        (fun p _ => (p.1 - 1, p.2))
        (fun p' _ => (p'.1 + 1, p'.2))
        (fun p hp => ?_)
        (fun p' hp' => ?_)
        (fun p hp => ?_)
        (fun p' _ => ?_)
        (fun p hp => ?_)
      · simp only [A_pos, Finset.mem_filter] at hp
        simp only [A_low, Finset.mem_filter]
        have hwt := (mem_AIndex_iff hq.pos).mp hp.1
        have hle_mul : q * (p.1 - 1) ≤ q * p.1 := Nat.mul_le_mul_left q (Nat.sub_le p.1 1)
        have hmem1 : (p.1 - 1, p.2) ∈ AIndex m q :=
          (mem_AIndex_iff hq.pos).mpr (by omega)
        have hsub_add : (p.1 - 1 + 1, p.2) = p :=
          Prod.ext (by omega) rfl
        rw [hsub_add]
        exact ⟨hmem1, hp.1⟩
      · simp only [A_low, Finset.mem_filter] at hp'
        simp only [A_pos, Finset.mem_filter]
        exact ⟨hp'.2, Nat.succ_pos _⟩
      · simp only [A_pos, Finset.mem_filter] at hp
        exact Prod.ext (by omega) rfl
      · exact Prod.ext rfl rfl
      · simp only [A_pos, Finset.mem_filter] at hp
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hp.2.ne'
        rcases p with ⟨pr, ν⟩
        dsimp only at hr ⊢
        subst hr
        congr 1
        dsimp only [intBinomBasis]
        push_cast
        have harg : x + 1 + c₀ = (x + c₀) + 1 := by omega
        rw [harg, ← sub_mul, ← Int.cast_sub, intChoose_add_one_sub]
    dsimp only [P]
    calc
      (∑ p ∈ AIndex m q, lamA p * (intBinomBasis c₀ p (x + 1) y : K)) -
          z_tilde * ∑ p ∈ AIndex m q, lamA p * (intBinomBasis c₀ p x y : K)
        = (∑ p ∈ AIndex m q, (1 - z_tilde) * lamA p * (intBinomBasis c₀ p x y : K)) +
            ∑ p ∈ AIndex m q, lamA p * ((intBinomBasis c₀ p (x + 1) y : K) - (intBinomBasis c₀ p x y : K)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p ∈ AIndex m q,
            ((1 - z_tilde) * lamA p + lamA (p.1 + 1, p.2)) * (intBinomBasis c₀ p x y : K) := by
          rw [hstep_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
  -- Apply Lemma 2.1 over K to deduce (1 - z_tilde) * lamA p + lamA (p.1 + 1, p.2) = 0 on AIndex
  have hrec_A : ∀ p ∈ AIndex m q, (1 - z_tilde) * lamA p + lamA (p.1 + 1, p.2) = 0 := by
    refine weighted_binomial_eval_eq_zero hm hq hv hv_mod fun s hs => ?_
    rw [← hshift_basis s.1 s.2]
    exact hP_diff s hs
  have h1z_ne : 1 - z_tilde ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hlamA_zero : ∀ p : ℕ × (Fin m → ℕ), lamA p = 0 := by
    have hdesc : ∀ (k : ℕ) (r : ℕ) (ν : Fin m → ℕ), m + 1 - r ≤ k → lamA (r, ν) = 0 := by
      intro k
      induction k with
      | zero =>
        intro r ν hle
        have hr_ge : m + 1 ≤ r := by omega
        have hnotA : (r, ν) ∉ AIndex m q := by
          intro hmem
          have hwt := (mem_AIndex_iff hq.pos).mp hmem
          have h1 : paramD m q ≤ q * r := by
            dsimp only [paramD]
            rw [mul_comm (m + 1) q]
            exact Nat.mul_le_mul_left q hr_ge
          omega
        simp [lamA, hnotA]
      | succ k ihk =>
        intro r ν hle
        by_cases hmem : (r, ν) ∈ AIndex m q
        · have hnext : lamA (r + 1, ν) = 0 := ihk (r + 1) ν (by omega)
          have hrel := hrec_A (r, ν) hmem
          dsimp only at hrel
          rw [hnext, add_zero] at hrel
          exact (mul_eq_zero.mp hrel).resolve_left h1z_ne
        · simp [lamA, hmem]
    intro p
    exact hdesc (m + 1 - p.1) p.1 p.2 le_rfl
  -- Consequently P = 0 and G vanishes on gridV
  have hG_zero_V : ∀ s ∈ gridV m q v, G s.2 = 0 := by
    intro s hsV
    have hsS : s ∈ gridS m q v := Finset.mem_union_left _ hsV
    have hrel := hrelS s hsS
    have hP0 : P s.1 s.2 = 0 := by
      dsimp only [P]
      exact Finset.sum_eq_zero fun p _ => by rw [hlamA_zero p, zero_mul]
    rw [hP0, zero_add] at hrel
    have hznz : z_tilde ^ shiftedX m q s ≠ 0 := pow_ne_zero _ hz0
    have hfnz : (∏ i : Fin m, f i ^ s.2 i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (div_ne_zero (mul_ne_zero (hρ i) (hϖ i)) hρ_star)
    exact (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero hznz hfnz)
  -- Express G as an AIndex binomial combination with r = 0 and apply Lemma 2.1 again
  let coeffG : (ℕ × (Fin m → ℕ)) → K := fun p =>
    if p.1 = 0 then muC p.2 else 0
  have hC_sub_A : ∀ β ∈ CIndex m q, (0, β) ∈ AIndex m q := by
    intro β hβ
    have h2 : 2 * ∑ i, β i < paramD m q := mem_CIndex_iff.mp hβ
    exact (mem_AIndex_iff hq.pos).mpr (by omega)
  have hG_eval : ∀ s ∈ gridV m q v,
      ∑ p ∈ AIndex m q, coeffG p * (intBinomBasis c₀ p s.1 s.2 : K) = 0 := by
    intro s hsV
    have hrew :
        ∑ p ∈ AIndex m q, coeffG p * (intBinomBasis c₀ p s.1 s.2 : K) = G s.2 := by
      dsimp only [G]
      let imgC := (CIndex m q).image fun β => ((0 : ℕ), β)
      have hsub : imgC ⊆ AIndex m q := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨β, hβ, rfl⟩
        exact hC_sub_A β hβ
      have htrim :
          ∑ p ∈ AIndex m q, coeffG p * (intBinomBasis c₀ p s.1 s.2 : K) =
            ∑ p ∈ imgC, coeffG p * (intBinomBasis c₀ p s.1 s.2 : K) := by
        symm
        refine Finset.sum_subset hsub fun p _ hnot => ?_
        by_cases hp0 : p.1 = 0
        · have hnotC : p.2 ∉ CIndex m q := by
            intro hmemC
            apply hnot
            exact Finset.mem_image.mpr ⟨p.2, hmemC, Prod.ext hp0.symm rfl⟩
          simp [coeffG, muC, lamC, hnotC]
        · simp [coeffG, hp0]
      rw [htrim, Finset.sum_image (fun β₁ _ β₂ _ heq => (Prod.mk.inj heq).2)]
      refine Finset.sum_congr rfl fun β _ => ?_
      dsimp only [coeffG, intBinomBasis]
      simp
    rw [hrew]
    exact hG_zero_V s hsV
  have hcoeffG_zero := weighted_binomial_eval_eq_zero hm hq hv hv_mod hG_eval
  have hlamC_zero : ∀ β ∈ CIndex m q, lamC β = 0 := by
    intro β hβ
    have h0 := hcoeffG_zero (0, β) (hC_sub_A β hβ)
    dsimp only [coeffG, ↓reduceIte, muC] at h0
    have hfac_ne : ρ_star ^ paramK m q * (∏ i : Fin m, (ρ i ^ β i)⁻¹) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hρ_star)
        (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero _ (hρ i)))
    exact (mul_eq_zero.mp h0).resolve_right hfac_ne
  ext row
  rcases row with ⟨p, hp⟩ | ⟨β, hβ⟩
  · have := hlamA_zero p
    simpa [lamA, hp] using this
  · have := hlamC_zero β hβ
    simpa [lamC, hβ] using this

/-- Pasten's `(N₀ + N₁) × |S|` matrix over any characteristic-zero field `K` admits an injective
column selection `colSel : PastenRow m q → PastenCol m q v` with nonzero square determinant. -/
theorem exists_nonsingular_submatrix_pastenMatrix {K : Type*} [Field K] [CharZero K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (hv_mod : ∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i)
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (hz1 : z_tilde ≠ 1)
    {ϖ : Fin m → K} (hϖ : ∀ i : Fin m, ϖ i ≠ 0)
    {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    {ρ : Fin m → K} (hρ : ∀ i : Fin m, ρ i ≠ 0) :
    ∃ colSel : PastenRow m q → PastenCol m q v,
      Function.Injective colSel ∧
      ((pastenMatrix m q v z_tilde ϖ ρ_star ρ).submatrix id colSel).det ≠ 0 := by
  classical
  refine exists_submatrix_det_ne_zero_of_vecMul_injective
    (pastenMatrix m q v z_tilde ϖ ρ_star ρ) fun u hu =>
      pastenMatrix_vecMul_eq_zero hm hq hv hv_mod hz0 hz1 hϖ hρ_star hρ hu

end NumberFieldSubexponentialAbc
