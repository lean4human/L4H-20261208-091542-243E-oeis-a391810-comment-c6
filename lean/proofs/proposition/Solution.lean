/-
The order lemmas adapt the Laurent summand calculation in HannaLaurentRowSums.lean
by the TrureTuring contributors, Apache-2.0, at 319003fd4fb142c40fd66dcc33ac1295944461b1.
https://github.com/the-omega-institute/trureturing/blob/319003fd4fb142c40fd66dcc33ac1295944461b1/D5/S3/ArithSums/HannaLaurentRowSums.lean
The proof of the odd-row coefficient uses the unique summand of lowest order.
-/
import Target
import Mathlib.Tactic

open scoped BigOperators
open HahnSeries
open A391810C6

private theorem monomial_ne_zero (j : ℤ) : monomial j ≠ 0 :=
  single_ne_zero one_ne_zero

private theorem binomial_order_top (j : ℤ) (hj : j ≠ 0) :
    (1 - monomial j).orderTop = ((min 0 j : ℤ) : WithTop ℤ) := by
  rcases lt_or_gt_of_ne hj with h | h
  · rw [sub_eq_add_neg, orderTop_add_eq_right]
    · simp [monomial, min_eq_right h.le]
    · simpa [monomial] using h
  · rw [orderTop_sub]
    · simp [min_eq_left h.le]
    · simpa [monomial] using h

private theorem binomial_ne_zero (j : ℤ) (hj : j ≠ 0) : 1 - monomial j ≠ 0 := by
  have h := binomial_order_top j hj
  intro he
  rw [he, orderTop_zero] at h
  exact WithTop.top_ne_coe h

private theorem binomial_order (j : ℤ) (hj : j ≠ 0) :
    (1 - monomial j).order = min 0 j :=
  WithTop.coe_inj.mp
    ((order_eq_orderTop_of_ne_zero (binomial_ne_zero j hj)).trans (binomial_order_top j hj))

private theorem inverse_order (f : LaurentSeries ℚ) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h := order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at h
  omega

private theorem integer_power_order (f : LaurentSeries ℚ) (hf : f ≠ 0) (a : ℤ) :
    (f ^ a).order = a * f.order := by
  cases a with
  | ofNat a => simp [zpow_natCast]
  | negSucc a =>
    rw [zpow_negSucc, inverse_order _ (pow_ne_zero _ hf), order_pow]
    simp [Int.negSucc_eq]
    ring

private theorem summand_order (r : ℕ) (j : ℤ) (hj : j ≠ 0) :
    (summand r j).order = j + ((r : ℤ) + j) * min 0 j := by
  rw [summand, order_mul (monomial_ne_zero j) (zpow_ne_zero _ (binomial_ne_zero j hj)),
    integer_power_order _ (binomial_ne_zero j hj), binomial_order j hj]
  simp [monomial]

private theorem leading_coefficient_pow (f : LaurentSeries ℚ) (m : ℕ) :
    (f ^ m).leadingCoeff = f.leadingCoeff ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, leadingCoeff_mul, ih, pow_succ]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hr : 0 < 2 * n - 1 := by omega
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hr' : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  have hnegative : -(n : ℤ) < 0 := by omega
  unfold T
  rw [finsum_eq_single _ (-(n : ℤ))]
  · have ho := summand_order (2 * n - 1) (-(n : ℤ)) hnegative.ne
    rw [min_eq_right hnegative.le, hr'] at ho
    have horder : (summand (2 * n - 1) (-(n : ℤ))).order = -((n ^ 2 : ℕ) : ℤ) := by
      rw [ho, hcast]
      ring
    rw [← horder, ← leadingCoeff_eq, summand,
      show ((2 * n - 1 : ℕ) : ℤ) + -(n : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, leadingCoeff_mul, leading_coefficient_pow]
    have hbin : (1 - monomial (-(n : ℤ))).leadingCoeff = -1 := by
      rw [leadingCoeff_eq, binomial_order _ hnegative.ne, min_eq_right hnegative.le]
      simp [monomial, coeff_one, hnegative.ne]
    rw [hbin]
    simp [monomial]
  · intro j hj
    rcases lt_trichotomy j 0 with h | rfl | h
    · apply coeff_eq_zero_of_lt_order
      rw [summand_order _ _ h.ne, min_eq_right h.le, hr', hcast]
      have hsq : 0 < (j + (n : ℤ)) ^ 2 := sq_pos_of_ne_zero (by omega)
      nlinarith
    · simp [summand, monomial, zpow_natCast, hr.ne', single_zero_one]
    · apply coeff_eq_zero_of_lt_order
      rw [summand_order _ _ h.ne', min_eq_left h.le, mul_zero, add_zero]
      have hsq : (0 : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by positivity
      omega
