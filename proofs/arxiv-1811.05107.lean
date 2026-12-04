import OMAStatements.S_arxiv_1811_05107

namespace OMA_arxiv_1811_05107

open PowerSeries OMA.S_arxiv_1811_05107

private lemma natCast_ne_zero_powerSeries {K : Type} [Field K] [CharZero K] (m : ℕ) :
    ((m + 1 : ℕ) : PowerSeries K) ≠ 0 := by
  intro h
  have h0 : coeff 0 ((m + 1 : ℕ) : PowerSeries K) = 0 := by rw [h, map_zero]
  have h1 : coeff 0 ((m + 1 : ℕ) : PowerSeries K) = ((m + 1 : ℕ) : K) := by
    rw [← map_natCast (C (R := K)), coeff_zero_C]
  rw [h1] at h0
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) h0

private lemma coeff_sub_eq_zero {K : Type} [Field K] [CharZero K]
    (P : PowerSeries K) (Y : PowerSeries (PowerSeries K))
    (h0 : coeff 0 Y = P)
    (heq : derivative (PowerSeries K) Y -
        C (X * derivative K P) * (X * derivative (PowerSeries K) Y) =
      C X * ((Y - C P) * spectralDerivative Y)) :
    ∀ n : ℕ, coeff n (Y - C P) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [map_sub, h0, coeff_zero_C, sub_self]
    | succ m =>
      have hcoeff := congrArg (coeff m) heq
      rw [map_sub, coeff_derivative, coeff_C_mul, coeff_C_mul] at hcoeff
      have hXderiv : coeff m (X * derivative (PowerSeries K) Y) = 0 := by
        cases m with
        | zero =>
          rw [coeff_zero_X_mul]
        | succ j =>
          rw [coeff_succ_X_mul, coeff_derivative]
          have hj : coeff (j + 1) (Y - C P) = 0 := ih (j + 1) (Nat.lt_succ_self (j + 1))
          rw [map_sub, coeff_C, if_neg (Nat.succ_ne_zero j), sub_zero] at hj
          rw [hj, zero_mul]
      have hrhs : coeff m ((Y - C P) * spectralDerivative Y) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hlt : p.1 < m + 1 := Nat.lt_succ_of_le (Nat.le.intro (Finset.mem_antidiagonal.mp hp))
        rw [ih p.1 hlt, zero_mul]
      rw [hXderiv, mul_zero, sub_zero, hrhs, mul_zero] at hcoeff
      have hsucc : coeff (m + 1) Y = 0 := by
        rcases mul_eq_zero.mp hcoeff with hY | hcast
        · exact hY
        · exact False.elim (natCast_ne_zero_powerSeries (K := K) m (by rw [Nat.cast_succ]; exact hcast))
      rw [map_sub, hsucc, coeff_C, if_neg (Nat.succ_ne_zero m), sub_zero]

end OMA_arxiv_1811_05107

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107.main := by
  intro K _ _ P Y h0 heq
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact OMA_arxiv_1811_05107.coeff_sub_eq_zero P Y h0 heq n
