module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.NormNum.Prime
/-!
# Elementary Dyadic Prime Count and Fejér Second-Moment Arc Selection

This module proves two unconditional, completely elementary analytic lemmas used in the
sub-exponential `abc` theorem over arbitrary algebraic number fields:

1. **Chebyshev dyadic prime count (`card_primes_Ioc_dyadic_gt`)**: for every `d ≥ 16384`,
   the interval `(d / 2, d]` contains strictly more than `(d : ℝ) / (16 * Real.log d)` primes.
2. **Fejér cosine-kernel second-moment arc selection (`exists_good_prime_and_arc_points`)**:
   given a subset `Jset ⊆ [1, A / 4]` of cardinality `N` satisfying
   `131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / d) * Real.log d ≤ N`, there exists a prime
   `q ∈ (d / 2, d]` such that every target residue `q * j_star / A + i / m` (`0 ≤ i < m`)
   is approximated within `1 / (4 * m)` modulo `ℤ` by `q * j_i / A` for some `j_i ∈ Jset`.
-/

set_option autoImplicit false

@[expose] public section

namespace NumberFieldSubexponentialAbc

open scoped Finset
open Real

/-! ## Section 1: Chebyshev Dyadic Prime Lower Bound -/

/-- Concavity inequality bounding `x * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ (5 * x / 6)`
for all `x ≥ 8192`. -/
lemma chebyshev_real_aux_inequality {x : ℝ} (hx : (8192 : ℝ) ≤ x) :
    x * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ (5 * x / 6) := by
  let f : ℝ → ℝ := fun t => log t + √(2 * t) * log (2 * t) - log 4 / 6 * t
  have hf' : ∀ t, 0 < t → 0 < t * (2 * t) ^ √(2 * t) / 4 ^ (t / 6) := fun t ht =>
    div_pos (mul_pos ht (rpow_pos_of_pos (mul_pos two_pos ht) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ t, 0 < t → f t = log (t * (2 * t) ^ √(2 * t) / 4 ^ (t / 6)) := by
    intro t ht
    have h2 : 0 < 2 * t := mul_pos two_pos ht
    have hpow : 0 < (2 * t) ^ √(2 * t) := rpow_pos_of_pos h2 _
    rw [log_div (mul_pos ht hpow).ne' (rpow_pos_of_pos four_pos _).ne',
      log_mul ht.ne' hpow.ne', log_rpow h2, log_rpow zero_lt_four,
      ← mul_div_right_comm, ← mul_div, mul_comm t]
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num1) hx
  rw [← div_le_one (rpow_pos_of_pos four_pos (5 * x / 6)), ← div_div_eq_mul_div,
    ← rpow_sub four_pos, show 5 * x / 6 - 2 * x / 3 = x / 6 by ring,
    ← log_nonpos_iff (hf' x hx0).le, ← hf x hx0]
  have hconc : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · exact strictConcaveOn_log_Ioi.concaveOn.subset
          (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
      convert!
        ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
        using 1
      ext t
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ two_pos]
      norm_num1
      rfl
    · apply ConvexOn.smul
      · exact div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
      · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (hconc.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 8192, by norm_num1, by norm_num1, hx, ?_, ?_⟩
  · have hs : √(2 * 18 : ℝ) = 6 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), hs, one_le_div (by norm_num1)]
    norm_num1
  · have hs : √(2 * 8192 : ℝ) = 128 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, hs,
      div_le_one (by positivity)]
    conv in (2 * 8192 : ℝ) => equals 2 ^ 14 => norm_num1
    conv in (8192 : ℝ) => equals 2 ^ 13 => norm_num1
    conv in (128 : ℝ) => rw [← Nat.cast_ofNat]
    rw [rpow_natCast, ← pow_mul, ← pow_add]
    conv in (4 : ℝ) => equals (2 : ℝ) ^ (2 : ℝ) => rw [rpow_two]; norm_num1
    rw [← rpow_mul (by norm_num1 : (0 : ℝ) ≤ 2), ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num1)
    norm_num1

/-- Upper bound on `(2 * n).choose n` retaining the prime factors in `(n, 2 * n]`. -/
lemma centralBinom_le_mul_primes_Ioc (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt hn
  have n2_pos : 1 ≤ 2 * n := Nat.mul_pos (by decide) n_pos
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  have hprod : n.centralBinom = ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    refine (Finset.prod_filter_of_ne fun p _ h => ?_).symm
    by_contra hp
    exact h (by simp [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp])
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not _ (· ≤ n)]
  refine mul_le_mul' ?_ ?_
  · let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    have hsub : ∏ p ∈ ((Finset.range (2 * n + 1)).filter Nat.Prime).filter (· ≤ n), f p =
        ∏ p ∈ S, f p := by
      symm
      refine Finset.prod_subset (fun p hp => ?_) (fun p hp hnot => ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨⟨by omega, hp.2⟩, by omega⟩
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hp hnot
        have hnot' : ¬ p < 2 * n / 3 + 1 := fun hlt => hnot ⟨hlt, hp.1.2⟩
        have hle : p ≤ n := hp.2
        have h23 : 2 * n < 3 * p := by omega
        show p ^ n.centralBinom.factorization p = 1
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle h23, pow_zero]
    rw [hsub, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    refine mul_le_mul' ?_ ?_
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (Nat.mul_pos (by decide) n_pos)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · have hEq : ((Finset.range (2 * n + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ n) =
        (Finset.Ioc n (2 * n)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun h => ⟨⟨by omega, by omega⟩, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, by omega⟩⟩
    rw [hEq]
    refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (Nat.mul_pos (by decide) n_pos)
    rw [Finset.prod_const]

/-- **Lemma P (Elementary Chebyshev Dyadic Prime Count)**:
For every integer `d ≥ 16384`, the interval `(d / 2, d]` contains strictly more than
`(d : ℝ) / (16 * Real.log d)` primes. -/
theorem card_primes_Ioc_dyadic_gt {d : ℕ} (hd : 16384 ≤ d) :
    (d : ℝ) / (16 * Real.log d) < (((Finset.Ioc (d / 2) d).filter Nat.Prime).card : ℝ) := by
  set n : ℕ := d / 2
  have hn : 8192 ≤ n := by omega
  have hsub : (Finset.Ioc n (2 * n)).filter Nat.Prime ⊆ (Finset.Ioc (d / 2) d).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  set P := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have h1 : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h2 : n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ P.card :=
    centralBinom_le_mul_primes_Ioc n (by omega)
  have h3 : (4 : ℝ) ^ (n : ℝ) <
      ((n : ℝ) * (2 * (n : ℝ)) ^ √(2 * (n : ℝ)) * (4 : ℝ) ^ (2 * (n : ℝ) / 3)) *
        (2 * (n : ℝ)) ^ P.card := by
    have hnat : (4 ^ n : ℕ) <
        n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ P.card) :=
      lt_of_lt_of_le h1 (Nat.mul_le_mul_left n h2)
    have hcast : ((4 : ℝ) ^ n) <
        (n : ℝ) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) *
          (2 * (n : ℝ)) ^ P.card) := by
      exact_mod_cast hnat
    rw [rpow_natCast]
    refine lt_of_lt_of_le hcast ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsq : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * (n : ℝ)) := by
      exact_mod_cast Real.nat_sqrt_le_real_sqrt
    have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
      have : (3 : ℝ) * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le (2 * n) 3
      linarith
    calc
      (n : ℝ) * (2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3)
        = (n : ℝ) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) : ℝ) * (4 : ℝ) ^ ((2 * n / 3 : ℕ) : ℝ) := by
            rw [rpow_natCast, rpow_natCast]
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) ^ √(2 * (n : ℝ)) * (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
            gcongr <;> linarith [show (1 : ℝ) ≤ 2 * (n : ℝ) by norm_cast; omega]
  have h4 : (4 : ℝ) ^ ((n : ℝ) / 6) < (2 * (n : ℝ)) ^ P.card := by
    have haux := chebyshev_real_aux_inequality (x := (n : ℝ)) (by exact_mod_cast hn)
    have h4' : (4 : ℝ) ^ (n : ℝ) < (4 : ℝ) ^ (5 * (n : ℝ) / 6) * (2 * (n : ℝ)) ^ P.card :=
      lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_right haux (by positivity))
    have hsplit : (4 : ℝ) ^ (n : ℝ) = (4 : ℝ) ^ (5 * (n : ℝ) / 6) * (4 : ℝ) ^ ((n : ℝ) / 6) := by
      rw [← rpow_add four_pos]
      congr 1
      ring
    rw [hsplit] at h4'
    exact lt_of_mul_lt_mul_left h4' (by positivity)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) :=
    Real.log_pos (by norm_cast; omega)
  have hlogd_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by norm_cast; omega)
  have hlog : ((n : ℝ) / 6) * Real.log 4 < (P.card : ℝ) * Real.log (2 * (n : ℝ)) := by
    have := Real.log_lt_log (by positivity) h4
    rwa [Real.log_rpow four_pos, Real.log_pow] at this
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h_prod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h_exp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have h_exp1 : Real.exp 1 ≤ 4 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 2 * 2 :=
        mul_le_mul h_exp_half h_exp_half (Real.exp_nonneg _) (by norm_num)
      rw [← Real.exp_add] at hsq
      norm_num at hsq
      exact hsq
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h_exp1
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ Real.log (d : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.mul_div_le d 2)
  have hdn : (d : ℝ) / 16 < (n : ℝ) / 6 := by
    have : d ≤ 2 * n + 1 := by omega
    have hr : (d : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    have hn_r : (8192 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hP : (d : ℝ) / (16 * Real.log d) < (P.card : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      (d : ℝ) < 16 * ((n : ℝ) / 6) := by linarith
      _ ≤ 16 * (((n : ℝ) / 6) * Real.log 4) := by nlinarith
      _ < 16 * ((P.card : ℝ) * Real.log (2 * (n : ℝ))) := by linarith
      _ ≤ 16 * ((P.card : ℝ) * Real.log d) := by gcongr
      _ = (P.card : ℝ) * (16 * Real.log d) := by ring
  exact lt_of_lt_of_le hP (by exact_mod_cast Finset.card_le_card hsub)

/-! ## Section 2: Real Cosine Fejér Kernel and Second-Moment Discrepancy -/

/-- Distance from a real number `θ` to the nearest integer, realized via `⌊θ + 1 / 2⌋`. -/
noncomputable def distInt (θ : ℝ) : ℝ :=
  |θ - (⌊θ + 1 / 2⌋ : ℝ)|

lemma distInt_nonneg (θ : ℝ) : 0 ≤ distInt θ := abs_nonneg _

lemma distInt_le_half (θ : ℝ) : distInt θ ≤ 1 / 2 := by
  rw [distInt, abs_le]
  have h1 : (⌊θ + 1 / 2⌋ : ℝ) ≤ θ + 1 / 2 := Int.floor_le (θ + 1 / 2)
  have h2 : θ + 1 / 2 < (⌊θ + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (θ + 1 / 2)
  constructor <;> linarith

lemma distInt_pos_of_not_int {θ : ℝ} (h : ∀ k : ℤ, θ ≠ (k : ℝ)) : 0 < distInt θ := by
  rw [distInt, abs_pos, sub_ne_zero]
  exact h ⌊θ + 1 / 2⌋

/-- Jordan's inequality modulo `ℤ`: `2 * distInt θ ≤ |Real.sin (π * θ)|`. -/
lemma two_mul_distInt_le_abs_sin_pi (θ : ℝ) : 2 * distInt θ ≤ |Real.sin (Real.pi * θ)| := by
  set k : ℤ := ⌊θ + 1 / 2⌋
  set δ : ℝ := θ - (k : ℝ)
  have hθ : Real.pi * θ = Real.pi * δ + (k : ℝ) * Real.pi := by
    dsimp only [δ]
    ring
  have hsin_eq : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * δ)| := by
    rw [hθ, Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, abs_mul,
      Real.abs_cos_int_mul_pi, mul_one]
  rw [hsin_eq]
  have hδ_le : |δ| ≤ 1 / 2 := distInt_le_half θ
  have habs_sin : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    rcases le_or_gt 0 δ with h0 | h0
    · rw [abs_of_nonneg h0]
      have h1 : 0 ≤ Real.pi * δ := mul_nonneg Real.pi_pos.le h0
      have h2 : Real.pi * δ ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_nonneg h0 ▸ hδ_le]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
    · rw [abs_of_neg h0]
      have h1 : 0 ≤ Real.pi * (-δ) := by nlinarith [Real.pi_pos]
      have h2 : Real.pi * (-δ) ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_neg h0 ▸ hδ_le]
      have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [show Real.pi * δ = -(Real.pi * (-δ)) by ring, Real.sin_neg]
      rw [hneg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
  rw [habs_sin]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hjordan := Real.mul_le_sin
    (show 0 ≤ Real.pi * |δ| by positivity)
    (show Real.pi * |δ| ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
  have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * distInt θ := by
    dsimp only [distInt, δ, k]
    field_simp [hpi_ne]
  linarith

/-- Unnormalized Dirichlet cosine sum `1 + 2 * ∑_{b=1}^{L} cos(2π b θ)`. -/
noncomputable def dirichletCos (L : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ b ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (b : ℝ) * θ)

lemma sin_mul_dirichletCos (L : ℕ) (θ : ℝ) :
    Real.sin (Real.pi * θ) * dirichletCos L θ =
      Real.sin ((2 * (L : ℝ) + 1) * Real.pi * θ) := by
  induction L with
  | zero =>
    simp [dirichletCos]
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext b
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (L + 1) ∉ Finset.Icc 1 L := by simp
    have hstep : dirichletCos (L + 1) θ =
        dirichletCos L θ + 2 * Real.cos (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * θ) := by
      simp only [dirichletCos, hIcc, Finset.sum_insert hnot]
      ring
    rw [hstep, mul_add, ih]
    push_cast
    have hprod :
        Real.sin (Real.pi * θ) * (2 * Real.cos (2 * Real.pi * ((L : ℝ) + 1) * θ)) =
          Real.sin ((2 * ((L : ℝ) + 1) + 1) * Real.pi * θ) -
            Real.sin ((2 * (L : ℝ) + 1) * Real.pi * θ) := by
      have ha : (2 * ((L : ℝ) + 1) + 1) * Real.pi * θ =
          2 * Real.pi * ((L : ℝ) + 1) * θ + Real.pi * θ := by ring
      have hb : (2 * (L : ℝ) + 1) * Real.pi * θ =
          2 * Real.pi * ((L : ℝ) + 1) * θ - Real.pi * θ := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- Unnormalized Fejér cosine kernel `L + 2 * ∑_{b=1}^{L-1} (L - b) cos(2π b θ)`. -/
noncomputable def fejerU (L : ℕ) (θ : ℝ) : ℝ :=
  (L : ℝ) + 2 * ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * Real.cos (2 * Real.pi * (b : ℝ) * θ)

lemma fejerU_succ_sub (L : ℕ) (hl : 1 ≤ L) (θ : ℝ) :
    fejerU (L + 1) θ - fejerU L θ = dirichletCos L θ := by
  have hIco : Finset.Ico 1 (L + 1) = insert L (Finset.Ico 1 L) := by
    ext b
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hIcc : Finset.Icc 1 L = insert L (Finset.Ico 1 L) := by
    ext b
    simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : L ∉ Finset.Ico 1 L := by simp
  simp only [fejerU, dirichletCos, hIco, hIcc, Finset.sum_insert hnot, Nat.add_sub_self_left,
    Nat.cast_one, one_mul]
  have hdiff :
      ∑ b ∈ Finset.Ico 1 L, ((L + 1 - b : ℕ) : ℝ) * Real.cos (2 * Real.pi * (b : ℝ) * θ) -
        ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * Real.cos (2 * Real.pi * (b : ℝ) * θ) =
      ∑ b ∈ Finset.Ico 1 L, Real.cos (2 * Real.pi * (b : ℝ) * θ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hblt : b < L := (Finset.mem_Ico.mp hb).2
    have hcast : ((L + 1 - b : ℕ) : ℝ) - ((L - b : ℕ) : ℝ) = 1 := by
      have : L + 1 - b = (L - b) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
      ring
    calc
      ((L + 1 - b : ℕ) : ℝ) * Real.cos (2 * Real.pi * (b : ℝ) * θ) -
          ((L - b : ℕ) : ℝ) * Real.cos (2 * Real.pi * (b : ℝ) * θ)
        = (((L + 1 - b : ℕ) : ℝ) - ((L - b : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (b : ℝ) * θ) := by ring
      _ = Real.cos (2 * Real.pi * (b : ℝ) * θ) := by rw [hcast, one_mul]
  push_cast
  linarith

lemma two_sin_sq_mul_fejerU (L : ℕ) (hl : 1 ≤ L) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) ^ 2 * fejerU L θ =
      2 * Real.sin (Real.pi * (L : ℝ) * θ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction k with
  | zero =>
    simp [fejerU]
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    have hstep := fejerU_succ_sub (1 + k) hk1 θ
    have hfejer : fejerU (1 + (k + 1)) θ = fejerU (1 + k) θ + dirichletCos (1 + k) θ := by
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
      linarith
    rw [hfejer, mul_add, ih hk1]
    have hdir :
        2 * Real.sin (Real.pi * θ) ^ 2 * dirichletCos (1 + k) θ =
          2 * Real.sin (Real.pi * θ) * Real.sin ((2 * ((1 + k : ℕ) : ℝ) + 1) * Real.pi * θ) := by
      calc
        2 * Real.sin (Real.pi * θ) ^ 2 * dirichletCos (1 + k) θ
          = 2 * Real.sin (Real.pi * θ) * (Real.sin (Real.pi * θ) * dirichletCos (1 + k) θ) := by ring
        _ = 2 * Real.sin (Real.pi * θ) * Real.sin ((2 * ((1 + k : ℕ) : ℝ) + 1) * Real.pi * θ) := by
            rw [sin_mul_dirichletCos]
    rw [hdir]
    set m_r : ℝ := ((1 + k : ℕ) : ℝ)
    have hcast : ((1 + (k + 1) : ℕ) : ℝ) = m_r + 1 := by
      dsimp only [m_r]
      push_cast
      ring
    rw [hcast]
    -- Show 2 sin²(π m θ) + 2 sin(π θ) sin((2m+1) π θ) = 2 sin²(π (m+1) θ)
    have htrig :
        2 * Real.sin (Real.pi * (m_r + 1) * θ) ^ 2 - 2 * Real.sin (Real.pi * m_r * θ) ^ 2 =
          2 * Real.sin (Real.pi * θ) * Real.sin ((2 * m_r + 1) * Real.pi * θ) := by
      have h1 : Real.pi * (m_r + 1) * θ = (m_r + 1 / 2) * Real.pi * θ + (1 / 2) * Real.pi * θ := by ring
      have h2 : Real.pi * m_r * θ = (m_r + 1 / 2) * Real.pi * θ - (1 / 2) * Real.pi * θ := by ring
      have h3 : (2 * m_r + 1) * Real.pi * θ = 2 * ((m_r + 1 / 2) * Real.pi * θ) := by ring
      have h4 : Real.pi * θ = 2 * ((1 / 2) * Real.pi * θ) := by ring
      rw [h1, h2, h3, h4, Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.sin_two_mul]
      ring
    linarith

lemma cos_two_mul_int_pi (m : ℤ) : Real.cos (2 * (m : ℝ) * Real.pi) = 1 := by
  have h1 : 2 * (m : ℝ) * Real.pi = 2 * ((m : ℝ) * Real.pi) := by ring
  rw [h1, Real.cos_two_mul]
  have hsq : Real.cos ((m : ℝ) * Real.pi) ^ 2 = 1 := by
    rw [← sq_abs, Real.abs_cos_int_mul_pi, one_pow]
  linarith

lemma sin_two_mul_int_pi (m : ℤ) : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
  have h1 : 2 * (m : ℝ) * Real.pi = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1]
  exact Real.sin_int_mul_pi (2 * m)

lemma fejerU_nonneg (L : ℕ) (hl : 1 ≤ L) (θ : ℝ) : 0 ≤ fejerU L θ := by
  by_cases hsin : Real.sin (Real.pi * θ) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hcos : ∀ b : ℕ, Real.cos (2 * Real.pi * (b : ℝ) * θ) = 1 := by
      intro b
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hθ : θ = (k : ℝ) := by
        apply mul_left_cancel₀ hpi
        linarith
      rw [hθ, show 2 * Real.pi * (b : ℝ) * (k : ℝ) = 2 * (((b : ℤ) * k : ℤ) : ℝ) * Real.pi by
        push_cast; ring]
      exact cos_two_mul_int_pi ((b : ℤ) * k)
    have hsum : 0 ≤ ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * Real.cos (2 * Real.pi * (b : ℝ) * θ) := by
      refine Finset.sum_nonneg fun b _ => ?_
      rw [hcos b, mul_one]
      positivity
    dsimp only [fejerU]
    linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
  · have hpos : 0 < 2 * Real.sin (Real.pi * θ) ^ 2 := by positivity
    have hid := two_sin_sq_mul_fejerU L hl θ
    have hrhs : 0 ≤ 2 * Real.sin (Real.pi * (L : ℝ) * θ) ^ 2 := by positivity
    nlinarith

lemma fejerU_le_of_distInt_ge {L : ℕ} (hl : 1 ≤ L) {θ ξ : ℝ} (hξ : 0 < ξ)
    (hdist : ξ ≤ distInt θ) : fejerU L θ ≤ 1 / (4 * ξ ^ 2) := by
  have hsin_ge : 2 * ξ ≤ |Real.sin (Real.pi * θ)| :=
    le_trans (by linarith) (two_mul_distInt_le_abs_sin_pi θ)
  have hsq : 4 * ξ ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hsin_ge
    rw [abs_mul_abs_self] at this
    nlinarith
  have hid := two_sin_sq_mul_fejerU L hl θ
  have hle1 : Real.sin (Real.pi * (L : ℝ) * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hnn : 0 ≤ fejerU L θ := fejerU_nonneg L hl θ
  have hmul : (8 * ξ ^ 2) * fejerU L θ ≤ 2 := by
    calc
      (8 * ξ ^ 2) * fejerU L θ ≤ (2 * Real.sin (Real.pi * θ) ^ 2) * fejerU L θ := by
        nlinarith
      _ = 2 * Real.sin (Real.pi * (L : ℝ) * θ) ^ 2 := hid
      _ ≤ 2 := by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## Section 3: Orthogonality Modulo `A`, Lemma F, and Dyadic Prime-Arc Selection -/

/-- Exact cosine sum over `0 ≤ r < A`: equals `A` when `(A : ℤ) ∣ t`, and `0` otherwise. -/
lemma sum_cos_range_mod {A : ℕ} (hA : 1 ≤ A) (t : ℤ) :
    ∑ r ∈ Finset.range A, Real.cos (2 * Real.pi * (r : ℝ) * (t : ℝ) / (A : ℝ)) =
      if (A : ℤ) ∣ t then (A : ℝ) else 0 := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ r ∈ Finset.range A,
        Real.cos (2 * Real.pi * (r : ℝ) * (((A : ℤ) * q : ℤ) : ℝ) / (A : ℝ)) = 1 := by
      intro r _
      have harg : 2 * Real.pi * (r : ℝ) * (((A : ℤ) * q : ℤ) : ℝ) / (A : ℝ) =
          2 * (((r : ℤ) * q : ℤ) : ℝ) * Real.pi := by
        push_cast
        field_simp [hA_pos.ne']
      rw [harg]
      exact cos_two_mul_int_pi ((r : ℤ) * q)
    rw [Finset.sum_congr rfl hterm]
    simp
  · set θ₀ : ℝ := (t : ℝ) / (A : ℝ)
    have hnot_int : ∀ k : ℤ, θ₀ ≠ (k : ℝ) := by
      intro k hk
      apply hdvd
      have h1 : (t : ℝ) = (k : ℝ) * (A : ℝ) := by
        dsimp only [θ₀] at hk
        exact (div_eq_iff hA_pos.ne').mp hk
      have h1' : (t : ℝ) = (A : ℝ) * (k : ℝ) := by linarith
      have h2 : t = (A : ℤ) * k := by exact_mod_cast h1'
      exact ⟨k, h2⟩
    have hsin_ne : Real.sin (Real.pi * θ₀) ≠ 0 := by
      have hpos : 0 < distInt θ₀ := distInt_pos_of_not_int hnot_int
      have hge := two_mul_distInt_le_abs_sin_pi θ₀
      intro h0
      rw [h0, abs_zero] at hge
      linarith
    let g : ℕ → ℝ := fun r => Real.sin ((2 * (r : ℝ) - 1) * Real.pi * θ₀)
    have htele :
        2 * Real.sin (Real.pi * θ₀) *
            ∑ r ∈ Finset.range A, Real.cos (2 * Real.pi * (r : ℝ) * (t : ℝ) / (A : ℝ)) =
          g A - g 0 := by
      rw [Finset.mul_sum, ← Finset.sum_range_sub g A]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [g, θ₀]
      push_cast
      have ha : (2 * ((r : ℝ) + 1) - 1) * Real.pi * ((t : ℝ) / (A : ℝ)) =
          2 * Real.pi * (r : ℝ) * (t : ℝ) / (A : ℝ) + Real.pi * ((t : ℝ) / (A : ℝ)) := by ring
      have hb : (2 * (r : ℝ) - 1) * Real.pi * ((t : ℝ) / (A : ℝ)) =
          2 * Real.pi * (r : ℝ) * (t : ℝ) / (A : ℝ) - Real.pi * ((t : ℝ) / (A : ℝ)) := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    have hg_eq : g A = g 0 := by
      dsimp only [g]
      have hAθ : (A : ℝ) * θ₀ = (t : ℝ) := mul_div_cancel₀ (t : ℝ) hA_pos.ne'
      have harg : (2 * (A : ℝ) - 1) * Real.pi * θ₀ =
          (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi * θ₀ + 2 * (t : ℝ) * Real.pi := by
        push_cast
        calc
          (2 * (A : ℝ) - 1) * Real.pi * θ₀
            = -Real.pi * θ₀ + 2 * ((A : ℝ) * θ₀) * Real.pi := by ring
          _ = (2 * (0 : ℝ) - 1) * Real.pi * θ₀ + 2 * (t : ℝ) * Real.pi := by rw [hAθ]; ring
      rw [harg, Real.sin_add, cos_two_mul_int_pi t, sin_two_mul_int_pi t]
      ring
    rw [hg_eq, sub_self] at htele
    exact (mul_eq_zero.mp htele).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- For `Jset ⊆ [0, A)` and `b ≥ 1`, at most `Jset.card * b` pairs `(j, k) ∈ Jset ×ˢ Jset`
satisfy `(A : ℤ) ∣ b * (j - k)`. -/
lemma card_pairs_dvd_mul_sub_le {A b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b)
    {Jset : Finset ℕ} (hJ : ∀ j ∈ Jset, j < A) :
    ((Jset ×ˢ Jset).filter (fun p => (A : ℤ) ∣ (b : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).card ≤
      Jset.card * b := by
  set g : ℕ := Nat.gcd A b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b hA
  have hg_le : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right A b)
  set A' : ℕ := A / g
  have hA_eq : A' * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A b)
  have hA'_pos : 0 < A' := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hA_eq
    omega
  have hcop : Nat.Coprime A' (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrow : ∀ j ∈ Jset,
      (Jset.filter (fun (k : ℕ) => (A : ℤ) ∣ (b : ℤ) * ((j : ℤ) - (k : ℤ)))).card ≤ b := by
    intro j _
    let S_j := Jset.filter (fun (k : ℕ) => (A : ℤ) ∣ (b : ℤ) * ((j : ℤ) - (k : ℤ)))
    have h_mod : ∀ k ∈ S_j, k % A' = j % A' := by
      intro k hk
      have hdvd : (A : ℤ) ∣ (b : ℤ) * ((j : ℤ) - (k : ℤ)) := (Finset.mem_filter.mp hk).2
      obtain ⟨m, hm⟩ := hdvd
      have hb_eq : b = (b / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right A b)).symm
      have hcancel : (A' : ℤ) * m = ((b / g : ℕ) : ℤ) * ((j : ℤ) - (k : ℤ)) := by
        apply mul_right_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast hg_pos.ne')
        calc
          (A' : ℤ) * m * (g : ℤ) = ((A' * g : ℕ) : ℤ) * m := by push_cast; ring
          _ = (A : ℤ) * m := by rw [hA_eq]
          _ = (b : ℤ) * ((j : ℤ) - (k : ℤ)) := hm.symm
          _ = (((b / g) * g : ℕ) : ℤ) * ((j : ℤ) - (k : ℤ)) := by congr 2
          _ = ((b / g : ℕ) : ℤ) * ((j : ℤ) - (k : ℤ)) * (g : ℤ) := by push_cast; ring
      have hdvd' : (A' : ℤ) ∣ ((b / g : ℕ) : ℤ) * ((j : ℤ) - (k : ℤ)) := ⟨m, hcancel.symm⟩
      have hcopZ : IsCoprime (A' : ℤ) ((b / g : ℕ) : ℤ) := hcop.isCoprime
      have hdvd_diff : (A' : ℤ) ∣ ((j : ℤ) - (k : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd'
      have hmodZ : (j : ℤ) % (A' : ℤ) = (k : ℤ) % (A' : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_diff)
      exact_mod_cast hmodZ.symm
    have h_card : S_j.card ≤ (Finset.range g).card := by
      refine Finset.card_le_card_of_injOn (fun k => k / A') (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ hq => ?_)
      · rw [Finset.mem_coe, Finset.mem_range]
        have hk' : k ∈ S_j := Finset.mem_coe.mp hk
        have hklt : k < A' * g := hA_eq ▸ hJ k (Finset.mem_filter.mp hk').1
        exact Nat.div_lt_of_lt_mul (by linarith)
      · dsimp only at hq
        have hm1 := h_mod k₁ (Finset.mem_coe.mp hk₁)
        have hm2 := h_mod k₂ (Finset.mem_coe.mp hk₂)
        rw [← Nat.div_add_mod k₁ A', ← Nat.div_add_mod k₂ A', hq, hm1, hm2]
    rw [Finset.card_range] at h_card
    exact h_card.trans hg_le
  have hprod_eq :
      ((Jset ×ˢ Jset).filter (fun p => (A : ℤ) ∣ (b : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).card =
        ∑ j ∈ Jset, (Jset.filter (fun (k : ℕ) => (A : ℤ) ∣ (b : ℤ) * ((j : ℤ) - (k : ℤ)))).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  rw [hprod_eq]
  exact (Finset.sum_le_sum hrow).trans (by simp [mul_comm])

/-- A multiplier `r` is `ξ`-good for `Jset` modulo `A` if every `γ : ℝ` lies within `ξ`
(modulo `ℤ`) of `(r * j : ℝ) / A` for at least one `j ∈ Jset`. -/
def IsArcGood (A : ℕ) (Jset : Finset ℕ) (ξ : ℝ) (r : ℕ) : Prop :=
  ∀ γ : ℝ, ∃ j ∈ Jset, distInt ((r : ℝ) * (j : ℝ) / (A : ℝ) - γ) < ξ

/-- Periodic sum over `Finset.Ioc (d / 2) d` bounded by `(d / A + 1)` full periods. -/
lemma sum_Ioc_periodic_le {A d : ℕ} (hA : 1 ≤ A) {Φ : ℕ → ℝ}
    (hnn : ∀ r, 0 ≤ Φ r) (hper : ∀ r, Φ (r % A) = Φ r) :
    ∑ r ∈ Finset.Ioc (d / 2) d, Φ r ≤
      ((d / A + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range A, Φ r := by
  have hsub : ∑ r ∈ Finset.Ioc (d / 2) d, Φ r ≤ ∑ r ∈ Finset.range (d + 1), Φ r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun r _ _ => hnn r)
    rw [Finset.mem_range]
    have := (Finset.mem_Ioc.mp hr).2
    omega
  refine hsub.trans ?_
  let P := Finset.range (d / A + 1) ×ˢ Finset.range A
  have hinj : ∑ r ∈ Finset.range (d + 1), Φ r ≤ ∑ p ∈ P, Φ p.2 := by
    have hmap : ∑ r ∈ Finset.range (d + 1), Φ r =
        ∑ p ∈ (Finset.range (d + 1)).image (fun r => (r / A, r % A)), Φ p.2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun r _ => (hper r).symm
      · intro r₁ _ r₂ _ heq
        have hq : r₁ / A = r₂ / A := (Prod.mk.inj heq).1
        have hm : r₁ % A = r₂ % A := (Prod.mk.inj heq).2
        rw [← Nat.div_add_mod r₁ A, ← Nat.div_add_mod r₂ A, hq, hm]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hnn p.2)
    rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt r hA⟩
    have hle : r / A ≤ d / A := Nat.div_le_div_right (by omega)
    omega
  refine hinj.trans (le_of_eq ?_)
  rw [Finset.sum_product]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Elementary Cauchy-Schwarz on a `Finset`: `(∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        2 * (s.card : ℝ) * (∑ x ∈ s, f x ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have hinner : ∀ x : α,
        ∑ y ∈ s, (f x - f y) ^ 2 =
          (s.card : ℝ) * f x ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, f y ^ 2 := by
      intro x
      have : ∀ y : α, (f x - f y) ^ 2 = f x ^ 2 + (-2 * f x * f y + f y ^ 2) := fun y => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hinner]
    have : ∀ x : α,
        (s.card : ℝ) * f x ^ 2 - 2 * f x * (∑ y ∈ s, f y) + (∑ y ∈ s, f y ^ 2) =
          (s.card : ℝ) * f x ^ 2 + (-(2 * (∑ y ∈ s, f y) * f x) + (∑ y ∈ s, f y ^ 2)) :=
      fun x => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Lemma F (Elementary Fejér Second-Moment Bound on Bad Multipliers)**:
For any subset `Bad ⊆ (d / 2, d]` of multipliers `r` failing `IsArcGood A Jset (1 / (4 * m)) r`,
`Bad.card ≤ 4096 * m ^ 6 * (d + A) / Jset.card`. -/
lemma card_bad_multipliers_le {A d m : ℕ} {Jset Bad : Finset ℕ}
    (hA : 1 ≤ A) (hm : 2 ≤ m) (hJ_nonempty : Jset.Nonempty)
    (hJ_lt : ∀ j ∈ Jset, j < A)
    (hBad_sub : Bad ⊆ Finset.Ioc (d / 2) d)
    (hBad : ∀ r ∈ Bad, ¬ IsArcGood A Jset (1 / (4 * (m : ℝ))) r) :
    (Bad.card : ℝ) ≤
      4096 * (m : ℝ) ^ 6 * ((d : ℝ) + (A : ℝ)) / (Jset.card : ℝ) := by
  set N : ℕ := Jset.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hJ_nonempty
  have hN_r : (0 : ℝ) < (N : ℝ) := by positivity
  have hA_r : (0 : ℝ) < (A : ℝ) := by positivity
  set ξ : ℝ := 1 / (4 * (m : ℝ))
  have hξ_pos : 0 < ξ := by positivity
  set L : ℕ := 8 * m ^ 2
  have hL1 : 1 ≤ L := by dsimp only [L]; nlinarith
  have hL_r : (0 : ℝ) < (L : ℝ) := by positivity
  let C_sum : ℕ → ℕ → ℝ := fun b r =>
    ∑ j ∈ Jset, Real.cos (2 * Real.pi * (b : ℝ) * (r : ℝ) * (j : ℝ) / (A : ℝ))
  let S_sum : ℕ → ℕ → ℝ := fun b r =>
    ∑ j ∈ Jset, Real.sin (2 * Real.pi * (b : ℝ) * (r : ℝ) * (j : ℝ) / (A : ℝ))
  let E_r : ℕ → ℝ := fun r => ∑ b ∈ Finset.Ico 1 L, (C_sum b r ^ 2 + S_sum b r ^ 2)
  -- Step 1: lower bound E_r r ≥ N² / (16 L) for every bad r
  have hbad_lower : ∀ r : ℕ, ¬ IsArcGood A Jset ξ r → (N : ℝ) ^ 2 / (16 * (L : ℝ)) ≤ E_r r := by
    intro r hbad
    unfold IsArcGood at hbad
    push Not at hbad
    obtain ⟨γ, hγ⟩ := hbad
    -- Sum fejerU over j ∈ Jset
    have hsum_upper : ∑ j ∈ Jset, fejerU L ((r : ℝ) * (j : ℝ) / (A : ℝ) - γ) ≤
        (N : ℝ) * ((L : ℝ) / 2) := by
      have hterm : ∀ j ∈ Jset, fejerU L ((r : ℝ) * (j : ℝ) / (A : ℝ) - γ) ≤ (L : ℝ) / 2 := by
        intro j hj
        have h1 := fejerU_le_of_distInt_ge hL1 hξ_pos (hγ j hj)
        have h2 : 1 / (4 * ξ ^ 2) = (L : ℝ) / 2 := by
          dsimp only [ξ, L]
          push_cast
          field_simp
          ring
        linarith
      calc
        ∑ j ∈ Jset, fejerU L ((r : ℝ) * (j : ℝ) / (A : ℝ) - γ)
          ≤ ∑ _j ∈ Jset, ((L : ℝ) / 2) := Finset.sum_le_sum hterm
        _ = (N : ℝ) * ((L : ℝ) / 2) := by simp [N]
    have hsum_expand :
        ∑ j ∈ Jset, fejerU L ((r : ℝ) * (j : ℝ) / (A : ℝ) - γ) =
          (N : ℝ) * (L : ℝ) +
            2 * ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) *
              (Real.cos (2 * Real.pi * (b : ℝ) * γ) * C_sum b r +
                Real.sin (2 * Real.pi * (b : ℝ) * γ) * S_sum b r) := by
      simp only [fejerU, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, N]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [C_sum, S_sum]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : 2 * Real.pi * (b : ℝ) * ((r : ℝ) * (j : ℝ) / (A : ℝ) - γ) =
          2 * Real.pi * (b : ℝ) * (r : ℝ) * (j : ℝ) / (A : ℝ) - 2 * Real.pi * (b : ℝ) * γ := by ring
      rw [harg, Real.cos_sub]
      ring
    -- Hence (N * L) / 2 ≤ 2 * L * ∑_{b=1}^{L-1} |cos(...) C_b + sin(...) S_b|
    let term : ℕ → ℝ := fun b =>
      Real.cos (2 * Real.pi * (b : ℝ) * γ) * C_sum b r +
        Real.sin (2 * Real.pi * (b : ℝ) * γ) * S_sum b r
    have hlin : (N : ℝ) / 4 ≤ ∑ b ∈ Finset.Ico 1 L, |term b| := by
      have h1 : (N : ℝ) * ((L : ℝ) / 2) ≤
          2 * ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * (-term b) := by
        have : -∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * term b =
            ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * (-term b) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        linarith
      have h2 : ∑ b ∈ Finset.Ico 1 L, ((L - b : ℕ) : ℝ) * (-term b) ≤
          (L : ℝ) * ∑ b ∈ Finset.Ico 1 L, |term b| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hLb : ((L - b : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L b
        have hneg : -term b ≤ |term b| := neg_le_abs (term b)
        calc
          ((L - b : ℕ) : ℝ) * (-term b) ≤ ((L - b : ℕ) : ℝ) * |term b| :=
            mul_le_mul_of_nonneg_left hneg (by positivity)
          _ ≤ (L : ℝ) * |term b| :=
            mul_le_mul_of_nonneg_right hLb (abs_nonneg _)
      have h3 : (N : ℝ) * ((L : ℝ) / 2) ≤ 2 * ((L : ℝ) * ∑ b ∈ Finset.Ico 1 L, |term b|) :=
        le_trans h1 (by linarith)
      have h4 : (4 * (L : ℝ)) * ((N : ℝ) / 4) ≤ (4 * (L : ℝ)) * ∑ b ∈ Finset.Ico 1 L, |term b| := by
        linarith
      exact le_of_mul_le_mul_left h4 (by positivity)
    -- Pointwise Cauchy-Schwarz in ℝ²: |cos * C + sin * S|² ≤ C² + S², plus Finset Cauchy-Schwarz!
    have hpt : ∀ b : ℕ, |term b| ^ 2 ≤ C_sum b r ^ 2 + S_sum b r ^ 2 := by
      intro b
      rw [sq_abs]
      dsimp only [term]
      set c := Real.cos (2 * Real.pi * (b : ℝ) * γ)
      set s := Real.sin (2 * Real.pi * (b : ℝ) * γ)
      have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hlag : (c * C_sum b r + s * S_sum b r) ^ 2 + (s * C_sum b r - c * S_sum b r) ^ 2 =
          (c ^ 2 + s ^ 2) * (C_sum b r ^ 2 + S_sum b r ^ 2) := by ring
      nlinarith [sq_nonneg (s * C_sum b r - c * S_sum b r)]
    have hcs_fin : (∑ b ∈ Finset.Ico 1 L, |term b|) ^ 2 ≤
        ((Finset.Ico 1 L).card : ℝ) * ∑ b ∈ Finset.Ico 1 L, |term b| ^ 2 :=
      sq_sum_le_card_mul_sum_sq_finset (Finset.Ico 1 L) (fun b => |term b|)
    have hcard_le : ((Finset.Ico 1 L).card : ℝ) ≤ (L : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le L 1
    have hsq_lin : ((N : ℝ) / 4) ^ 2 ≤ (∑ b ∈ Finset.Ico 1 L, |term b|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hsum_pt : ∑ b ∈ Finset.Ico 1 L, |term b| ^ 2 ≤ E_r r :=
      Finset.sum_le_sum fun b _ => hpt b
    have hE_nn : 0 ≤ E_r r := Finset.sum_nonneg fun b _ => by positivity
    have hfinal : ((N : ℝ) / 4) ^ 2 ≤ (L : ℝ) * E_r r := by
      calc
        ((N : ℝ) / 4) ^ 2 ≤ (∑ b ∈ Finset.Ico 1 L, |term b|) ^ 2 := hsq_lin
        _ ≤ ((Finset.Ico 1 L).card : ℝ) * ∑ b ∈ Finset.Ico 1 L, |term b| ^ 2 := hcs_fin
        _ ≤ (L : ℝ) * E_r r := mul_le_mul hcard_le hsum_pt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 2: upper bound ∑_{r ∈ Ioc (d/2) d} E_r r
  have hperiod_one : ∀ b ∈ Finset.Ico 1 L,
      ∑ r ∈ Finset.range A, (C_sum b r ^ 2 + S_sum b r ^ 2) ≤ (A : ℝ) * (N : ℝ) * (b : ℝ) := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hexpand : ∀ r : ℕ,
        C_sum b r ^ 2 + S_sum b r ^ 2 =
          ∑ p ∈ Jset ×ˢ Jset,
            Real.cos (2 * Real.pi * (r : ℝ) * (((b : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)) : ℤ) : ℝ) / (A : ℝ)) := by
      intro r
      dsimp only [C_sum, S_sum]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.sum_product', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      have harg :
          2 * Real.pi * (r : ℝ) * ((b : ℝ) * ((p.1 : ℝ) - (p.2 : ℝ))) / (A : ℝ) =
            2 * Real.pi * (b : ℝ) * (r : ℝ) * (p.1 : ℝ) / (A : ℝ) -
              2 * Real.pi * (b : ℝ) * (r : ℝ) * (p.2 : ℝ) / (A : ℝ) := by ring
      rw [harg, Real.cos_sub]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    simp_rw [sum_cos_range_mod hA]
    have hfilt :
        ∑ p ∈ Jset ×ˢ Jset, (if (A : ℤ) ∣ (b : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)) then (A : ℝ) else 0) =
          (((Jset ×ˢ Jset).filter (fun p => (A : ℤ) ∣ (b : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).card : ℝ) *
            (A : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt]
    have hpairs := card_pairs_dvd_mul_sub_le hA hb1 hJ_lt
    have hpairs_r :
        (((Jset ×ˢ Jset).filter (fun p => (A : ℤ) ∣ (b : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))).card : ℝ) ≤
          (N : ℝ) * (b : ℝ) := by exact_mod_cast hpairs
    nlinarith
  have hE_per : ∀ r : ℕ, E_r (r % A) = E_r r := by
    intro r
    dsimp only [E_r]
    refine Finset.sum_congr rfl fun b _ => ?_
    set q_r : ℕ := r / A
    set m_r : ℕ := r % A
    have hq_eq : (r : ℝ) = (A : ℝ) * (q_r : ℝ) + (m_r : ℝ) := by
      exact_mod_cast (Nat.div_add_mod r A).symm
    have hC : C_sum b m_r = C_sum b r := by
      dsimp only [C_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg :
          2 * Real.pi * (b : ℝ) * (r : ℝ) * (j : ℝ) / (A : ℝ) =
            2 * Real.pi * (b : ℝ) * (m_r : ℝ) * (j : ℝ) / (A : ℝ) +
              2 * (((b : ℤ) * (q_r : ℤ) * (j : ℤ) : ℤ) : ℝ) * Real.pi := by
        rw [hq_eq]
        push_cast
        field_simp [hA_r.ne']
        ring
      rw [harg, Real.cos_add, cos_two_mul_int_pi, sin_two_mul_int_pi]
      ring
    have hS : S_sum b m_r = S_sum b r := by
      dsimp only [S_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg :
          2 * Real.pi * (b : ℝ) * (r : ℝ) * (j : ℝ) / (A : ℝ) =
            2 * Real.pi * (b : ℝ) * (m_r : ℝ) * (j : ℝ) / (A : ℝ) +
              2 * (((b : ℤ) * (q_r : ℤ) * (j : ℤ) : ℤ) : ℝ) * Real.pi := by
        rw [hq_eq]
        push_cast
        field_simp [hA_r.ne']
        ring
      rw [harg, Real.sin_add, cos_two_mul_int_pi, sin_two_mul_int_pi]
      ring
    rw [hC, hS]
  have hE_nn : ∀ r : ℕ, 0 ≤ E_r r := fun r => Finset.sum_nonneg fun _ _ => by positivity
  have hsum_Ioc :
      ∑ r ∈ Finset.Ioc (d / 2) d, E_r r ≤ ((d : ℝ) + (A : ℝ)) * (N : ℝ) * ((L : ℝ) ^ 2 / 2) := by
    have h1 := sum_Ioc_periodic_le (d := d) hA hE_nn hE_per
    have h2 : ∑ r ∈ Finset.range A, E_r r ≤ (A : ℝ) * (N : ℝ) * ((L : ℝ) ^ 2 / 2) := by
      dsimp only [E_r]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum hperiod_one).trans ?_
      rw [← Finset.mul_sum]
      have hsum_b : ∑ b ∈ Finset.Ico 1 L, (b : ℝ) ≤ (L : ℝ) ^ 2 / 2 := by
        have hsub_r : ∑ b ∈ Finset.Ico 1 L, (b : ℝ) ≤ ∑ b ∈ Finset.range L, (b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
            (fun _ _ _ => by positivity)
        have hind : ∀ k : ℕ, 2 * ∑ b ∈ Finset.range k, (b : ℝ) ≤ (k : ℝ) ^ 2 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ]
            push_cast
            nlinarith
        linarith [hind L]
      exact mul_le_mul_of_nonneg_left hsum_b (by positivity)
    have hdA : ((d / A + 1 : ℕ) : ℝ) * (A : ℝ) ≤ (d : ℝ) + (A : ℝ) := by
      have : (d / A) * A ≤ d := Nat.div_mul_le_self d A
      have hr : ((d / A : ℕ) : ℝ) * (A : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
      push_cast
      linarith
    calc
      ∑ r ∈ Finset.Ioc (d / 2) d, E_r r
        ≤ ((d / A + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range A, E_r r := h1
      _ ≤ ((d / A + 1 : ℕ) : ℝ) * ((A : ℝ) * (N : ℝ) * ((L : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (((d / A + 1 : ℕ) : ℝ) * (A : ℝ)) * ((N : ℝ) * ((L : ℝ) ^ 2 / 2)) := by ring
      _ ≤ ((d : ℝ) + (A : ℝ)) * ((N : ℝ) * ((L : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hdA (by positivity)
      _ = ((d : ℝ) + (A : ℝ)) * (N : ℝ) * ((L : ℝ) ^ 2 / 2) := by ring
  -- Step 3: combine lower and upper bounds on the bad subset
  have hBad_sum : (Bad.card : ℝ) * ((N : ℝ) ^ 2 / (16 * (L : ℝ))) ≤
      ∑ r ∈ Finset.Ioc (d / 2) d, E_r r := by
    calc
      (Bad.card : ℝ) * ((N : ℝ) ^ 2 / (16 * (L : ℝ)))
        = ∑ _r ∈ Bad, ((N : ℝ) ^ 2 / (16 * (L : ℝ))) := by simp
      _ ≤ ∑ r ∈ Bad, E_r r :=
          Finset.sum_le_sum fun r hr => hbad_lower r (hBad r hr)
      _ ≤ ∑ r ∈ Finset.Ioc (d / 2) d, E_r r :=
          Finset.sum_le_sum_of_subset_of_nonneg hBad_sub (fun r _ _ => hE_nn r)
  have hcomb : (Bad.card : ℝ) * ((N : ℝ) ^ 2 / (16 * (L : ℝ))) ≤
      ((d : ℝ) + (A : ℝ)) * (N : ℝ) * ((L : ℝ) ^ 2 / 2) :=
    hBad_sum.trans hsum_Ioc
  rw [le_div_iff₀ hN_r]
  have hL_val : (8 : ℝ) * (L : ℝ) ^ 3 = 4096 * (m : ℝ) ^ 6 := by
    dsimp only [L]
    push_cast
    ring
  have hmul :
      ((Bad.card : ℝ) * (N : ℝ)) * ((N : ℝ) / (16 * (L : ℝ))) ≤
        (8 * (L : ℝ) ^ 3 * ((d : ℝ) + (A : ℝ))) * ((N : ℝ) / (16 * (L : ℝ))) := by
    calc
      ((Bad.card : ℝ) * (N : ℝ)) * ((N : ℝ) / (16 * (L : ℝ)))
        = (Bad.card : ℝ) * ((N : ℝ) ^ 2 / (16 * (L : ℝ))) := by ring
      _ ≤ ((d : ℝ) + (A : ℝ)) * (N : ℝ) * ((L : ℝ) ^ 2 / 2) := hcomb
      _ = (8 * (L : ℝ) ^ 3 * ((d : ℝ) + (A : ℝ))) * ((N : ℝ) / (16 * (L : ℝ))) := by
          field_simp [hL_r.ne']
          ring
  have hdiv := le_of_mul_le_mul_right hmul (by positivity)
  rw [hL_val] at hdiv
  exact hdiv

/-- **Combined Prime-and-Arc Selection Theorem (Steps 4–5)**:
Given `A ≥ 1`, `m ≥ 2`, `d ≥ 16384`, `Jset ⊆ [1, A / 4]`, `j_star ∈ Jset`, and
`131072 * m ^ 6 * (1 + A / d) * log d ≤ Jset.card`, there exist a prime `q ∈ (d / 2, d]`,
selected indices `j_sel : Fin m → ℕ` in `Jset`, and integers `v : Fin m → ℤ` satisfying
`v i ≡ i (mod m)`, `|(j_sel i - j_star) / A - v i / (m q)| ≤ 1 / (4 m q)`, and
`|v i| ≤ m q / 2`. -/
theorem exists_good_prime_and_arc_points {A d m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m)
    (hd : 16384 ≤ d) {Jset : Finset ℕ} {j_star : ℕ} (hj_star : j_star ∈ Jset)
    (hJ_range : ∀ j ∈ Jset, 1 ≤ j ∧ j ≤ A / 4)
    (hN_large : 131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log d ≤ (Jset.card : ℝ)) :
    ∃ (q : ℕ) (j_sel : Fin m → ℕ) (v : Fin m → ℤ),
      q.Prime ∧ d / 2 < q ∧ q ≤ d ∧
      (∀ i : Fin m, j_sel i ∈ Jset) ∧
      (∀ i : Fin m, ∃ n_i : ℤ, v i = (i.val : ℤ) + (m : ℤ) * n_i) ∧
      (∀ i : Fin m,
        |(((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
            (v i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤ 1 / (4 * (m : ℝ) * (q : ℝ))) ∧
      (∀ i : Fin m, 2 * |(v i : ℝ)| ≤ (m : ℝ) * (q : ℝ)) := by
  classical
  have hJ_nonempty : Jset.Nonempty := ⟨j_star, hj_star⟩
  have hJ_lt : ∀ j ∈ Jset, j < A := by
    intro j hj
    have := (hJ_range j hj).2
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by norm_cast; omega)
  have hN_pos : (0 : ℝ) < (Jset.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ_nonempty
  set ξ : ℝ := 1 / (4 * (m : ℝ))
  let Primes := (Finset.Ioc (d / 2) d).filter Nat.Prime
  let Bad := (Finset.Ioc (d / 2) d).filter (fun r => ¬ IsArcGood A Jset ξ r)
  have hP_gt : (d : ℝ) / (16 * Real.log d) < (Primes.card : ℝ) := card_primes_Ioc_dyadic_gt hd
  have hBad_le : (Bad.card : ℝ) ≤ 4096 * (m : ℝ) ^ 6 * ((d : ℝ) + (A : ℝ)) / (Jset.card : ℝ) :=
    card_bad_multipliers_le hA hm hJ_nonempty hJ_lt (Finset.filter_subset _ _)
      (fun _ hr => (Finset.mem_filter.mp hr).2)
  have hBad_lt_P : Bad.card < Primes.card := by
    suffices (Bad.card : ℝ) < (Primes.card : ℝ) by exact_mod_cast this
    have h1 : 4096 * (m : ℝ) ^ 6 * ((d : ℝ) + (A : ℝ)) / (Jset.card : ℝ) ≤
        (d : ℝ) / (32 * Real.log d) := by
      rw [div_le_div_iff₀ hN_pos (by positivity)]
      have heq : (d : ℝ) + (A : ℝ) = (d : ℝ) * (1 + (A : ℝ) / (d : ℝ)) := by
        field_simp [hd_pos.ne']
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hN_large hd_pos.le
      linarith
    have h2 : (d : ℝ) / (32 * Real.log d) < (d : ℝ) / (16 * Real.log d) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (hBad_le.trans h1).trans_lt (h2.trans hP_gt)
  -- Since Bad.card < Primes.card, Primes \ Bad is nonempty!
  have hdiff_pos : 0 < (Primes \ Bad).card := by
    have := Finset.card_sdiff_add_card_inter Primes Bad
    have hinter : (Primes ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter] at hq_mem
  obtain ⟨⟨⟨hq_gt, hq_le⟩, hq_prime⟩, hq_not_bad⟩ := hq_mem
  have hq_good : IsArcGood A Jset ξ q := by
    by_contra hnot
    exact hq_not_bad ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, hnot⟩
  -- For each i : Fin m, select j_i ∈ Jset from hq_good at γ_i = q * j_star / A + i / m
  have hex_i : ∀ i : Fin m, ∃ (j_i : ℕ) (v_i : ℤ),
      j_i ∈ Jset ∧
      (∃ n_i : ℤ, v_i = (i.val : ℤ) + (m : ℤ) * n_i) ∧
      |(((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤ 1 / (4 * (m : ℝ) * (q : ℝ)) ∧
      2 * |(v_i : ℝ)| ≤ (m : ℝ) * (q : ℝ) := by
    intro i
    let γ_i : ℝ := (q : ℝ) * (j_star : ℝ) / (A : ℝ) + (i.val : ℝ) / (m : ℝ)
    obtain ⟨j_i, hj_i, hdist⟩ := hq_good γ_i
    set θ_i : ℝ := (q : ℝ) * (j_i : ℝ) / (A : ℝ) - γ_i
    set n_i : ℤ := ⌊θ_i + 1 / 2⌋
    set v_i : ℤ := (i.val : ℤ) + (m : ℤ) * n_i
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    have herr :
        (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v_i : ℝ) / ((m : ℝ) * (q : ℝ)) =
          (θ_i - (n_i : ℝ)) / (q : ℝ) := by
      dsimp only [θ_i, γ_i, v_i]
      push_cast
      field_simp [hq_pos.ne', hm_pos.ne', hA_pos.ne']
      ring
    have habs_err :
        |(((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v_i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤
          1 / (4 * (m : ℝ) * (q : ℝ)) := by
      rw [herr, abs_div, abs_of_pos hq_pos]
      have hd_lt : |θ_i - (n_i : ℝ)| < 1 / (4 * (m : ℝ)) := hdist
      rw [div_le_iff₀ hq_pos]
      have : 1 / (4 * (m : ℝ) * (q : ℝ)) * (q : ℝ) = 1 / (4 * (m : ℝ)) := by
        field_simp [hq_pos.ne', hm_pos.ne']
      linarith
    -- Finally bound 2 * |v_i| ≤ m * q using |(j_i - j_star) / A| < 1 / 4 (in fact ≤ (A/4 - 1)/A < 1/4!)
    have hlam : |((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
      have h1 := hJ_range j_i hj_i
      have h2 := hJ_range j_star hj_star
      have hA4 : 4 * (A / 4) ≤ A := Nat.mul_div_le A 4
      have hji : (1 : ℝ) ≤ (j_i : ℝ) ∧ (j_i : ℝ) ≤ (A : ℝ) / 4 := by
        refine ⟨by exact_mod_cast h1.1, ?_⟩
        have : 4 * (j_i : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 4 * j_i ≤ A)
        linarith
      have hjs : (1 : ℝ) ≤ (j_star : ℝ) ∧ (j_star : ℝ) ≤ (A : ℝ) / 4 := by
        refine ⟨by exact_mod_cast h2.1, ?_⟩
        have : 4 * (j_star : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 4 * j_star ≤ A)
        linarith
      rw [abs_le]
      constructor <;> linarith
    have hv_bound : 2 * |(v_i : ℝ)| ≤ (m : ℝ) * (q : ℝ) := by
      -- Multiply habs_err by m * q: |m q λ - v_i| ≤ 1 / 4 < 1 / 2, and |m q λ| ≤ m q / 4,
      -- so |v_i| ≤ m q / 4 + 1 / 4 ≤ m q / 2 (since m ≥ 2 and q ≥ 2 => m * q ≥ 4 => 1/4 ≤ m*q/4)!
      have hmq_pos : 0 < (m : ℝ) * (q : ℝ) := mul_pos hm_pos hq_pos
      have hmq_ge4 : (4 : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hdiff : |(v_i : ℝ) - (m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ))| ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left habs_err hmq_pos.le
        have hlhs :
            (m : ℝ) * (q : ℝ) *
              |(((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)) - (v_i : ℝ) / ((m : ℝ) * (q : ℝ))| =
            |(v_i : ℝ) - (m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ))| := by
          nth_rw 1 [← abs_of_pos hmq_pos]
          rw [← abs_mul, abs_sub_comm]
          congr 1
          field_simp [hmq_pos.ne']
        have hrhs : (m : ℝ) * (q : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) = 1 / 4 := by
          field_simp [hmq_pos.ne']
        linarith
      have hprod_le : |(m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ))| ≤
          (m : ℝ) * (q : ℝ) / 4 := by
        rw [abs_mul, abs_of_pos hmq_pos]
        have := mul_le_mul_of_nonneg_left hlam hmq_pos.le
        linarith
      have htri : |(v_i : ℝ)| ≤
          |(v_i : ℝ) - (m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ))| +
            |(m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ))| := by
        simpa using abs_add_le
          ((v_i : ℝ) - (m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)))
          ((m : ℝ) * (q : ℝ) * (((j_i : ℝ) - (j_star : ℝ)) / (A : ℝ)))
      linarith
    exact ⟨j_i, v_i, hj_i, ⟨n_i, rfl⟩, habs_err, hv_bound⟩
  choose j_sel v hj_mem hv_mod hv_approx hv_le using hex_i
  exact ⟨q, j_sel, v, hq_prime, hq_gt, hq_le, hj_mem, hv_mod, hv_approx, hv_le⟩

end NumberFieldSubexponentialAbc
