import ZwsCheckMirrorBins

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem distinct_bins (n m : ℕ) : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) (bin n m) := by
  intro i _ j _ u
  exact disjoint_left.mpr fun _ a b => u (bin_unique a b)

theorem scan (n m : ℕ) (z : Fin m → ℂ) (w : ℕ → ℝ) :
    ∑ j ∈ row n, ‖packet n m z j‖^2 * w j =
      ∑ i, ‖z i‖^2 * ∑ j ∈ bin n m i, w j := by
  have u : univ.biUnion (bin n m) ⊆ row n := by
    intro _ h
    obtain ⟨i,_,v⟩ := mem_biUnion.mp h
    exact bin_sub _ _ i v
  rw [← sum_subset u, sum_biUnion (distinct_bins n m)]
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ hj => by rw [packet_at hj z]
  · intro j _ v
    have h : ∀ i, j ∉ bin n m i := fun i e => v (mem_biUnion.mpr ⟨i,mem_univ i,e⟩)
    simp [packet_off h z]

theorem power_packet (n m : ℕ) (z : Fin m → ℂ) :
    power n (packet n m z) = strength m z * width n m := by
  simpa [power,strength,bin_card,nsmul_eq_mul,sum_mul] using scan n m z (fun _ => 1)

theorem whole_packet (n m : ℕ) (z : Fin m → ℂ) :
    whole n (packet n m z) = ∑ i, ‖z i‖^2 * points n m i := scan n m z (coeff n)

theorem coeff_nn (n i : ℕ) : 0 ≤ coeff n i := (actual_le n i).1.trans (actual_le n i).2

theorem points_nn (n m : ℕ) (i : Fin m) : 0 ≤ points n m i :=
  sum_nonneg fun _ _ => coeff_nn ..

theorem total_points (n m : ℕ) : ∑ i, points n m i ≤ weighted n (topEnd n) := by
  unfold points weighted
  rw [← sum_biUnion (distinct_bins n m)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => coeff_nn ..)
  intro j h
  obtain ⟨i,_,t⟩ := mem_biUnion.mp h
  exact bin_top _ _ i t

theorem strength_nn (m : ℕ) (z : Fin m → ℂ) : 0 ≤ strength m z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem strength_pos {z : Fin m → ℂ} (u : z ≠ 0) : 0 < strength m z := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp u
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr h) _⟩

#print axioms power_packet
#print axioms whole_packet
#print axioms total_points

end ZwsAudit.Mirror
end
