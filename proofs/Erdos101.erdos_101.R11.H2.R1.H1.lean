import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1

-- Step Erdos101.erdos_101.R11.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R11.H2.R1.
-- Key fact: two distinct collinear quadruples share at most one point, since otherwise
-- their union is a collinear set of at least five points of Z. The star cap, incidence sum,
-- pair packing and Cauchy-Schwarz energy bound follow by double counting.

namespace Erdos101R11H2R1H1Aux

/-- If `a`, `b`, `c` all lie on the line through `z` and `w` (with `z ≠ w`), they are
collinear. -/
theorem collinear_of_line (a b c z w : ℂ) (hzw : z ≠ w)
    (hA : ((a - z) * starRingEnd ℂ (w - z)).im = 0)
    (hB : ((b - z) * starRingEnd ℂ (w - z)).im = 0)
    (hC : ((c - z) * starRingEnd ℂ (w - z)).im = 0) :
    ((b - a) * starRingEnd ℂ (c - a)).im = 0 := by
  have hd : (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 ≠ 0 := by
    intro h0
    apply hzw
    have h1 : w.re - z.re = 0 := by nlinarith [sq_nonneg (w.re - z.re), sq_nonneg (w.im - z.im)]
    have h2 : w.im - z.im = 0 := by nlinarith [sq_nonneg (w.re - z.re), sq_nonneg (w.im - z.im)]
    apply Complex.ext <;> linarith
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im] at hA hB hC ⊢
  have key : ((b.im - a.im) * (c.re - a.re) - (b.re - a.re) * (c.im - a.im)) *
      ((w.re - z.re) ^ 2 + (w.im - z.im) ^ 2) = 0 := by
    linear_combination
      ((w.re - z.re) * (c.re - a.re) + (w.im - z.im) * (c.im - a.im)) * hB -
      ((w.re - z.re) * (c.re - a.re) + (w.im - z.im) * (c.im - a.im)) * hA -
      ((w.re - z.re) * (b.re - a.re) + (w.im - z.im) * (b.im - a.im)) * hC +
      ((w.re - z.re) * (b.re - a.re) + (w.im - z.im) * (b.im - a.im)) * hA
  rcases mul_eq_zero.mp key with h | h
  · linear_combination h
  · exact absurd h hd

end Erdos101R11H2R1H1Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1.H1 := by
  intro Z Q h5 hQ
  -- two distinct members of `Q` share at most one point
  have hinter : ∀ F ∈ Q, ∀ G ∈ Q, F ≠ G → ∀ z ∈ F, z ∈ G → ∀ w ∈ F, w ∈ G → z = w := by
    intro F hF G hG hFG z hzF hzG w hwF hwG
    by_contra hzw
    obtain ⟨hFZ, hF4, hFc⟩ := hQ F hF
    obtain ⟨hGZ, hG4, hGc⟩ := hQ G hG
    have hline : ∀ x ∈ F ∪ G, ((x - z) * starRingEnd ℂ (w - z)).im = 0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hFc z hzF x hx w hwF
      · exact hGc z hzG x hx w hwG
    have hcard : 5 ≤ (F ∪ G).card := by
      have hne : ¬ G ⊆ F := by
        intro hGF
        exact hFG (Finset.eq_of_subset_of_card_le hGF (by omega)).symm
      have hsub : F ⊂ F ∪ G := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro h
        apply hne
        rw [h]
        exact Finset.subset_union_right
      have := Finset.card_lt_card hsub
      omega
    obtain ⟨S, hS, hS5⟩ := Finset.exists_subset_card_eq hcard
    exact h5 S (hS.trans (Finset.union_subset hFZ hGZ)) hS5
      (fun a ha b hb c hc => Erdos101R11H2R1H1Aux.collinear_of_line a b c z w hzw
        (hline a (hS ha)) (hline b (hS hb)) (hline c (hS hc)))
  -- star degree cap
  have hstar : ∀ z ∈ Z, 3 * (Q.filter (fun F => z ∈ F)).card ≤ Z.card - 1 := by
    intro z hz
    have hdisj : ((Q.filter (fun F => z ∈ F) : Finset (Finset ℂ)) :
        Set (Finset ℂ)).PairwiseDisjoint (fun F => F.erase z) := by
      intro F hF G hG hFG
      rw [Finset.mem_coe, Finset.mem_filter] at hF hG
      show Disjoint (F.erase z) (G.erase z)
      rw [Finset.disjoint_left]
      intro x hxF hxG
      rw [Finset.mem_erase] at hxF hxG
      exact hxF.1 (hinter F hF.1 G hG.1 hFG z hF.2 hG.2 x hxF.2 hxG.2).symm
    have hcardU : ((Q.filter (fun F => z ∈ F)).biUnion (fun F => F.erase z)).card =
        ∑ F ∈ Q.filter (fun F => z ∈ F), (F.erase z).card := Finset.card_biUnion hdisj
    have hsum3 : ∑ F ∈ Q.filter (fun F => z ∈ F), (F.erase z).card =
        3 * (Q.filter (fun F => z ∈ F)).card := by
      rw [Finset.sum_const_nat (m := 3), mul_comm]
      intro F hF
      rw [Finset.mem_filter] at hF
      have h1 := Finset.card_erase_of_mem hF.2
      have h4 := (hQ F hF.1).2.1
      omega
    have hsubU : (Q.filter (fun F => z ∈ F)).biUnion (fun F => F.erase z) ⊆ Z.erase z := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨F, hF, hxF⟩ := hx
      rw [Finset.mem_filter] at hF
      rw [Finset.mem_erase] at hxF ⊢
      exact ⟨hxF.1, (hQ F hF.1).1 hxF.2⟩
    have := Finset.card_le_card hsubU
    rw [Finset.card_erase_of_mem hz, hcardU, hsum3] at this
    exact this
  -- incidence sum
  have hsum : ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Z) (t := Q) (r := fun z F => z ∈ F)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h, Finset.sum_const_nat (m := 4), mul_comm]
    intro F hF
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hQ F hF).1, (hQ F hF).2.1]
  refine ⟨?_, hstar, hsum, ?_⟩
  · calc 12 * Q.card = ∑ z ∈ Z, 3 * (Q.filter (fun F => z ∈ F)).card := by
          rw [← Finset.mul_sum, hsum]; ring
      _ ≤ ∑ _z ∈ Z, (Z.card - 1) := Finset.sum_le_sum hstar
      _ = Z.card * (Z.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  · have hcs : (∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card) ^ 2 ≤
        Z.card * ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [hsum] at hcs
    calc 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
      _ ≤ _ := hcs
