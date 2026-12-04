import OMAStatements.S_arxiv_2208_14597

namespace OMA_arxiv_2208_14597

open Dynamics Set UniformSpace
open scoped SetRel Uniformity

private lemma coverEntropyEntourage_le_zero_of_isCompact_fixed {X : Type*} [MetricSpace X]
    {T : X → X} {K L : Set X} (hLc : IsCompact L) (hfix : ∀ x ∉ K, T x = x)
    (hne : (L \ K).Nonempty) {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    coverEntropyEntourage T (L \ K) U ≤ 0 := by
  classical
  obtain ⟨V, hV, hVsymm, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨s, _, hs_cover⟩ := hLc.elim_nhds_subcover (fun x => ball x V)
    (fun x _ => ball_mem_nhds x hV)
  let s' : Finset X := s.filter (fun z => (ball z V ∩ (L \ K)).Nonempty)
  have hpick : ∀ z ∈ s', ∃ y : X, y ∈ ball z V ∧ y ∈ L \ K := by
    intro z hz
    obtain ⟨y, hy1, hy2⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨y, hy1, hy2⟩
  choose g hgV hgLK using hpick
  let t : Finset X := s'.attach.image (fun z => g z.1 z.2)
  have ht_cover : ∀ n : ℕ, IsDynCoverOf T (L \ K) U n t := by
    intro n x hx
    have hxL : x ∈ L := hx.1
    have hx_mem : x ∈ ⋃ z ∈ s, ball z V := hs_cover hxL
    simp only [Set.mem_iUnion] at hx_mem
    obtain ⟨z, hzs, hzx⟩ := hx_mem
    have hzs' : z ∈ s' := Finset.mem_filter.mpr ⟨hzs, ⟨x, hzx, hx⟩⟩
    refine ⟨g z hzs', ?_, ?_⟩
    · simp only [t, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨z, hzs', rfl⟩
    · rw [mem_dynEntourage]
      intro k _
      have hxk : T^[k] x = x := Function.IsFixedPt.iterate (hfix x hx.2) k
      have hgk : T^[k] (g z hzs') = g z hzs' :=
        Function.IsFixedPt.iterate (hfix _ (hgLK z hzs').2) k
      rw [hxk, hgk]
      have hxz : (x, z) ∈ V := hVsymm.symm z x hzx
      have hzy : (z, g z hzs') ∈ V := hgV z hzs'
      exact hVU ⟨z, hxz, hzy⟩
  have ht_ne : t.Nonempty := by
    have hcov0 := ht_cover 0
    have hne_set : (t : Set X).Nonempty := hcov0.nonempty hne
    exact Finset.coe_nonempty.mp hne_set
  have hcard_ne0 : (t.card : ENNReal) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr ht_ne.card_pos.ne'
  have hle : coverEntropyEntourage T (L \ K) U ≤
      ExpGrowth.expGrowthSup (fun _ : ℕ => (t.card : ENNReal)) := by
    refine ExpGrowth.expGrowthSup_monotone fun n => ?_
    have hm : coverMincard T (L \ K) U n ≤ (t.card : ENat) := (ht_cover n).coverMincard_le_card
    exact (ENat.toENNReal_mono hm).trans_eq (by simp)
  exact hle.trans_eq (ExpGrowth.expGrowthSup_const hcard_ne0 (ENNReal.natCast_ne_top t.card))

private lemma coverEntropy_diff_le_zero {X : Type*} [MetricSpace X]
    {T : X → X} {K L : Set X} (hLc : IsCompact L) (hfix : ∀ x ∉ K, T x = x) :
    coverEntropy T (L \ K) ≤ 0 := by
  rcases (L \ K).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, coverEntropy_empty]
    exact bot_le
  · exact iSup₂_le fun U hU => coverEntropyEntourage_le_zero_of_isCompact_fixed hLc hfix hne hU

end OMA_arxiv_2208_14597

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hKc hKne hfix hK
  rw [Dynamics.coverEntropy_restrict hK]
  unfold OMA.S_arxiv_2208_14597.compactSubsetEntropy
  apply le_antisymm
  · exact le_iSup (fun L : {L : Set X // IsCompact L} => Dynamics.coverEntropy T L.1) ⟨K, hKc⟩
  · refine iSup_le fun ⟨L, hLc⟩ => ?_
    dsimp only
    rw [← Set.inter_union_sdiff L K, Dynamics.coverEntropy_union]
    refine max_le (Dynamics.coverEntropy_monotone T Set.inter_subset_right) ?_
    exact (OMA_arxiv_2208_14597.coverEntropy_diff_le_zero hLc hfix).trans
      (Dynamics.coverEntropy_nonneg T hKne)
