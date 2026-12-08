import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Summable

open scoped BigOperators

noncomputable def A391810C6.monomial (j : ℤ) : LaurentSeries ℚ := HahnSeries.single j 1

/-- The original summand at the integer index `j`, expanded at zero. -/
noncomputable def A391810C6.summand (r : ℕ) (j : ℤ) : LaurentSeries ℚ :=
  A391810C6.monomial j * (1 - A391810C6.monomial j) ^ ((r : ℤ) + j)

/-- The coefficient of `x^(-k)` in the bilateral Laurent series. -/
noncomputable def A391810C6.T (r k : ℕ) : ℚ :=
  ∑ᶠ j : ℤ, (A391810C6.summand r j).coeff (-(k : ℤ))

/-- Paul D. Hanna's OEIS A391810 COMMENT (C.6). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → A391810C6.T (2 * n - 1) (n ^ 2) = (-1 : ℚ) ^ (n - 1)
