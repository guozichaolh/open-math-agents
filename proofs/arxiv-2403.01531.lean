import OMAStatements.S_arxiv_2403_01531
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

private lemma le_one_of_sq_add_sq_eq_one {r T : ℝ} (hr : 0 ≤ r) (h : r ^ 2 + T ^ 2 = 1) :
    r ≤ 1 := by
  nlinarith only [hr, h, sq_nonneg T]

private lemma starSphere_disjoint {k : ℤ} (hk : 2 ≤ |k|) :
    Disjoint (starSphere 0) (starSphere k) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, t, u⟩ ⟨hu, h0⟩ ⟨_, hk1⟩
  have h0' : (x ^ 2 + y ^ 2 + u) ^ 2 + t ^ 2 = 1 := by
    simpa [starSphere] using h0
  have hr0_nn : 0 ≤ x ^ 2 + y ^ 2 + u := by linarith only [hu, sq_nonneg x, sq_nonneg y]
  have hrk_nn : 0 ≤ (x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u := by
    linarith only [hu, sq_nonneg (x + 2 * (k : ℝ)), sq_nonneg y]
  have hr0 : x ^ 2 + y ^ 2 + u ≤ 1 := le_one_of_sq_add_sq_eq_one hr0_nn h0'
  have hrk : (x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u ≤ 1 := le_one_of_sq_add_sq_eq_one hrk_nn hk1
  have hksq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hki : (4 : ℤ) ≤ k ^ 2 := by
      have habs : (4 : ℤ) ≤ |k| ^ 2 := by nlinarith only [hk]
      rwa [sq_abs] at habs
    exact_mod_cast hki
  have hx1 : x ^ 2 ≤ 1 := by linarith only [hr0, hu, sq_nonneg y]
  have hx2 : (x + 2 * (k : ℝ)) ^ 2 ≤ 1 := by linarith only [hrk, hu, sq_nonneg y]
  have hid : 2 * (x ^ 2 + (x + 2 * (k : ℝ)) ^ 2) =
      (2 * x + 2 * (k : ℝ)) ^ 2 + 4 * (k : ℝ) ^ 2 := by ring
  linarith only [hid, hx1, hx2, hksq, sq_nonneg (2 * x + 2 * (k : ℝ))]

private lemma starSphere_zero_inter_one :
    starSphere 0 ∩ starSphere 1 = {(-1, 0, 0, 0)} := by
  ext ⟨x, y, t, u⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hu, h0⟩, ⟨_, h1⟩⟩
    have h0' : (x ^ 2 + y ^ 2 + u) ^ 2 + t ^ 2 = 1 := by
      simpa [starSphere] using h0
    have h1' : ((x + 2) ^ 2 + y ^ 2 + u) ^ 2 + (t - 4 * y) ^ 2 = 1 := by
      simpa [starSphere] using h1
    have hr0_nn : 0 ≤ x ^ 2 + y ^ 2 + u := by linarith only [hu, sq_nonneg x, sq_nonneg y]
    have hr1_nn : 0 ≤ (x + 2) ^ 2 + y ^ 2 + u := by
      linarith only [hu, sq_nonneg (x + 2), sq_nonneg y]
    have hr0 : x ^ 2 + y ^ 2 + u ≤ 1 := le_one_of_sq_add_sq_eq_one hr0_nn h0'
    have hr1 : (x + 2) ^ 2 + y ^ 2 + u ≤ 1 := le_one_of_sq_add_sq_eq_one hr1_nn h1'
    have hid : 2 * ((x + 1) ^ 2 + y ^ 2 + u) =
        (x ^ 2 + y ^ 2 + u) + ((x + 2) ^ 2 + y ^ 2 + u) - 2 := by ring
    have hsum : (x + 1) ^ 2 + y ^ 2 + u ≤ 0 := by linarith only [hid, hr0, hr1]
    have hxsq : (x + 1) ^ 2 = 0 := by linarith only [hsum, hu, sq_nonneg (x + 1), sq_nonneg y]
    have hysq : y ^ 2 = 0 := by linarith only [hsum, hu, sq_nonneg (x + 1), sq_nonneg y]
    have hu0 : u = 0 := by linarith only [hsum, hu, sq_nonneg (x + 1), sq_nonneg y]
    have hx : x = -1 := by
      have hx1 : x + 1 = 0 := sq_eq_zero_iff.mp hxsq
      linarith only [hx1]
    have hy : y = 0 := sq_eq_zero_iff.mp hysq
    have ht : t = 0 := by
      rw [hx, hy, hu0] at h0'
      have htsq : t ^ 2 = 0 := by linarith only [h0']
      exact sq_eq_zero_iff.mp htsq
    exact ⟨hx, hy, ht, hu0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [starSphere]
    refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩ <;> norm_num

end OMA_arxiv_2403_01531

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main :=
  ⟨fun _ hk => OMA_arxiv_2403_01531.starSphere_disjoint hk,
   OMA_arxiv_2403_01531.starSphere_zero_inter_one⟩
