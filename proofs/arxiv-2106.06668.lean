import OMAStatements.S_arxiv_2106_06668
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA_arxiv_2106_06668

open OMA.S_arxiv_2106_06668

private lemma sq_add_sq_le_four_thirds {r T : ℝ} (hr : 0 ≤ r) (h : r ^ 2 + T ^ 2 = 16 / 9) :
    r ≤ 4 / 3 := by
  nlinarith only [hr, h, sq_nonneg T]

private lemma sum_sq_contra {rj rk Tj Tk : ℝ}
    (h1 : rj ^ 2 + Tj ^ 2 = 16 / 9)
    (h2 : rk ^ 2 + Tk ^ 2 = 16 / 9)
    (hsum : 2 ≤ rj + rk)
    (hdiff : 16 ≤ 3 * (Tj - Tk) ^ 2) : False := by
  nlinarith only [h1, h2, hsum, hdiff, sq_nonneg (rj - rk), sq_nonneg (Tj + Tk)]

private lemma gap_ge_two_contra {a b Y u : ℝ} (hu : 0 ≤ u)
    (hr1 : a ^ 2 + Y ^ 2 + u ≤ 4 / 3)
    (hr2 : b ^ 2 + Y ^ 2 + u ≤ 4 / 3)
    (hgap : 4 ≤ b - a) : False := by
  nlinarith only [hu, hr1, hr2, hgap, sq_nonneg (a + b), sq_nonneg Y]

private lemma y_bound {a Y u : ℝ} (hu : 0 ≤ u)
    (hr1 : (a - 1) ^ 2 + Y ^ 2 + u ≤ 4 / 3)
    (hr2 : (a + 1) ^ 2 + Y ^ 2 + u ≤ 4 / 3) :
    Y ^ 2 ≤ 1 / 3 := by
  nlinarith only [hu, hr1, hr2, sq_nonneg a]

private lemma sqrt3_mul_ge_neg_one {y s : ℝ} (hs : s ^ 2 = 3) (hy : y ^ 2 ≤ 1 / 3) :
    -1 ≤ s * y := by
  nlinarith only [hs, hy, sq_nonneg (s * y + 1)]

private lemma sqrt3_mul_le_one {y s : ℝ} (hs : s ^ 2 = 3) (hy : y ^ 2 ≤ 1 / 3) :
    s * y ≤ 1 := by
  nlinarith only [hs, hy, sq_nonneg (s * y - 1)]

private lemma three_mul_sq_ge {d s : ℝ} (hs : s ^ 2 = 3) (h : 16 ≤ (s * d) ^ 2) :
    16 ≤ 3 * d ^ 2 := by
  have heq : (s * d) ^ 2 = s ^ 2 * d ^ 2 := by ring
  rw [heq, hs] at h
  exact h

private lemma plusSphere_disjoint_lt {j k : ℤ} (hjk : j < k) :
    Disjoint (plusSphere j) (plusSphere k) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, t, u⟩ ⟨hu, h1⟩ ⟨_, h2⟩
  have hr1_nn : 0 ≤ (x + 2 * (j : ℝ)) ^ 2 + y ^ 2 + u := by
    nlinarith only [hu, sq_nonneg (x + 2 * (j : ℝ)), sq_nonneg y]
  have hr2_nn : 0 ≤ (x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u := by
    nlinarith only [hu, sq_nonneg (x + 2 * (k : ℝ)), sq_nonneg y]
  have hr1_le := sq_add_sq_le_four_thirds hr1_nn h1
  have hr2_le := sq_add_sq_le_four_thirds hr2_nn h2
  by_cases hstep : k = j + 1
  · have hkcast : (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hstep
    have h1' : ((x + 2 * (j : ℝ) + 1 - 1) ^ 2 + y ^ 2 + u) ≤ 4 / 3 := by
      convert hr1_le using 2; ring
    have h2' : ((x + 2 * (j : ℝ) + 1 + 1) ^ 2 + y ^ 2 + u) ≤ 4 / 3 := by
      convert hr2_le using 2; rw [hkcast]; ring
    have hy_sq : y ^ 2 ≤ 1 / 3 := y_bound hu h1' h2'
    have hsum : 2 ≤ ((x + 2 * (j : ℝ)) ^ 2 + y ^ 2 + u) + ((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u) := by
      have heq : ((x + 2 * (j : ℝ)) ^ 2 + y ^ 2 + u) + ((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u) =
          2 * ((x + 2 * (j : ℝ) + 1) ^ 2 + 1 + y ^ 2 + u) := by rw [hkcast]; ring
      nlinarith only [heq, hu, sq_nonneg (x + 2 * (j : ℝ) + 1), sq_nonneg y]
    have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs_ne : Real.sqrt 3 ≠ 0 := hs_pos.ne'
    have hsy_ge : -1 ≤ Real.sqrt 3 * y := sqrt3_mul_ge_neg_one hs_sq hy_sq
    have hTd : (t - 8 * (j : ℝ) / Real.sqrt 3 - 4 * (j : ℝ) * y) -
        (t - 8 * (k : ℝ) / Real.sqrt 3 - 4 * (k : ℝ) * y) = 8 / Real.sqrt 3 + 4 * y := by
      rw [hkcast]; ring
    have hs_mul : Real.sqrt 3 * (8 / Real.sqrt 3 + 4 * y) = 8 + 4 * (Real.sqrt 3 * y) := by
      field_simp [hs_ne]
    have hge4 : 4 ≤ Real.sqrt 3 * (8 / Real.sqrt 3 + 4 * y) := by linarith only [hs_mul, hsy_ge]
    have hsq16 : 16 ≤ (Real.sqrt 3 * (8 / Real.sqrt 3 + 4 * y)) ^ 2 := by nlinarith only [hge4]
    have hdiff : 16 ≤ 3 * ((t - 8 * (j : ℝ) / Real.sqrt 3 - 4 * (j : ℝ) * y) -
        (t - 8 * (k : ℝ) / Real.sqrt 3 - 4 * (k : ℝ) * y)) ^ 2 := by
      rw [hTd]
      exact three_mul_sq_ge hs_sq hsq16
    exact sum_sq_contra h1 h2 hsum hdiff
  · have hge2 : j + 2 ≤ k := by omega
    have hge2r : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge2
    exact gap_ge_two_contra hu hr1_le hr2_le (by linarith only [hge2r])

private lemma minusSphere_disjoint_lt {j k : ℤ} (hjk : j < k) :
    Disjoint (minusSphere j) (minusSphere k) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, t, u⟩ ⟨hu, h1⟩ ⟨_, h2⟩
  have hr1_nn : 0 ≤ (x + 2 * (j : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u := by
    nlinarith only [hu, sq_nonneg (x + 2 * (j : ℝ)), sq_nonneg (y + 2 / Real.sqrt 3)]
  have hr2_nn : 0 ≤ (x + 2 * (k : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u := by
    nlinarith only [hu, sq_nonneg (x + 2 * (k : ℝ)), sq_nonneg (y + 2 / Real.sqrt 3)]
  have hr1_le := sq_add_sq_le_four_thirds hr1_nn h1
  have hr2_le := sq_add_sq_le_four_thirds hr2_nn h2
  by_cases hstep : k = j + 1
  · have hkcast : (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hstep
    have h1' : ((x + 2 * (j : ℝ) + 1 - 1) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) ≤ 4 / 3 := by
      convert hr1_le using 2; ring
    have h2' : ((x + 2 * (j : ℝ) + 1 + 1) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) ≤ 4 / 3 := by
      convert hr2_le using 2; rw [hkcast]; ring
    have hY_sq : (y + 2 / Real.sqrt 3) ^ 2 ≤ 1 / 3 := y_bound hu h1' h2'
    have hsum : 2 ≤ ((x + 2 * (j : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) +
        ((x + 2 * (k : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) := by
      have heq : ((x + 2 * (j : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) +
          ((x + 2 * (k : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) =
          2 * ((x + 2 * (j : ℝ) + 1) ^ 2 + 1 + (y + 2 / Real.sqrt 3) ^ 2 + u) := by
        rw [hkcast]; ring
      nlinarith only [heq, hu, sq_nonneg (x + 2 * (j : ℝ) + 1), sq_nonneg (y + 2 / Real.sqrt 3)]
    have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs_ne : Real.sqrt 3 ≠ 0 := hs_pos.ne'
    have hsY_le : Real.sqrt 3 * (y + 2 / Real.sqrt 3) ≤ 1 := sqrt3_mul_le_one hs_sq hY_sq
    have hsY_eq : Real.sqrt 3 * (y + 2 / Real.sqrt 3) = Real.sqrt 3 * y + 2 := by
      field_simp [hs_ne]
    have hTd : (t - 4 * (j : ℝ) * y + 4 * x / Real.sqrt 3) -
        (t - 4 * (k : ℝ) * y + 4 * x / Real.sqrt 3) = 4 * y := by
      rw [hkcast]; ring
    have hle : Real.sqrt 3 * (4 * y) ≤ -4 := by linarith only [hsY_le, hsY_eq]
    have hsq16 : 16 ≤ (Real.sqrt 3 * (4 * y)) ^ 2 := by nlinarith only [hle]
    have hdiff : 16 ≤ 3 * ((t - 4 * (j : ℝ) * y + 4 * x / Real.sqrt 3) -
        (t - 4 * (k : ℝ) * y + 4 * x / Real.sqrt 3)) ^ 2 := by
      rw [hTd]
      exact three_mul_sq_ge hs_sq hsq16
    exact sum_sq_contra h1 h2 hsum hdiff
  · have hge2 : j + 2 ≤ k := by omega
    have hge2r : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge2
    exact gap_ge_two_contra hu hr1_le hr2_le (by linarith only [hge2r])

end OMA_arxiv_2106_06668

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  constructor
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact OMA_arxiv_2106_06668.plusSphere_disjoint_lt h
    · exact (OMA_arxiv_2106_06668.plusSphere_disjoint_lt h).symm
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact OMA_arxiv_2106_06668.minusSphere_disjoint_lt h
    · exact (OMA_arxiv_2106_06668.minusSphere_disjoint_lt h).symm
