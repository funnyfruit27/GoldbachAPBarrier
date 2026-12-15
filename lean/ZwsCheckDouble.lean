import ZwsCheckPositive
import ZwsCheckCompare

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Unclipped sums. Every composite loses at least a factor 64 in the
weight. Both orientations still enter with their original signs. -/

def jointWeight (N m : ℕ) : ℝ := selector m * selector (N-m)
def filteredNet (j N : ℕ) : ℝ :=
  ∑ m ∈ middle N, (jointWeight N m)^j * rawReflectedTerm N m
def localLoss (N m : ℕ) : ℝ := max (-rawReflectedTerm N m) 0
def negativeMass (N : ℕ) := ∑ m ∈ middle N, localLoss N m

theorem joint_small (n : 1024 ≤ N) (h : m ∈ center N)
    (u : ¬(m.Prime ∧ (N-m).Prime)) : jointWeight N m ≤ 1/64 := by
  have j := center_gt_one (by omega) h
  have t₁ := center_gt_one (by omega) (reflect_center h)
  unfold jointWeight
  by_cases p₀ : m.Prime
  · rw [selector_true p₀,one_mul]
    exact selector_composite t₁ (fun i => u ⟨p₀,i⟩)
  · exact (mul_le_of_le_one_right (selector_nonneg m) (selector_le t₁)).trans
      (selector_composite j p₀)

theorem control_single (n : 1024 ≤ N) (h : m ∈ center N) {j : ℕ} (r₀ : j ≠ 0) :
    0 ≤ mirror N m - jointWeight N m ^ j * rawReflectedTerm N m ∧
    mirror N m - jointWeight N m ^ j * rawReflectedTerm N m ≤ (1/64)^j * localLoss N m := by
  rw [mirror_exact n h]
  by_cases u : m.Prime ∧ (N-m).Prime
  · rw [ite_eq_left u,jointWeight,selector_true u.1,selector_true u.2,
        one_mul,one_pow,one_mul,rawReflectedTerm,(true_pair n h u.1 u.2).1,sub_self]
    exact ⟨le_rfl,mul_nonneg (by positivity) (le_max_right ..)⟩
  rw [ite_eq_right u,zero_sub]
  by_cases z : Partner m ∧ (N-m).Prime
  · have v := selector_semiprime z.1 (fun a => u ⟨a,z.2⟩)
    rw [jointWeight,v,zero_mul,zero_pow r₀,zero_mul,neg_zero]
    exact ⟨le_rfl,mul_nonneg (by positivity) (le_max_right ..)⟩
  have a₁ : 0 ≤ -rawReflectedTerm N m := neg_nonneg.mpr (nonpositive n h z)
  have a₂ : 0 ≤ jointWeight N m := mul_nonneg (selector_nonneg _) (selector_nonneg _)
  rw [←mul_neg,localLoss,max_eq_left a₁]
  exact ⟨mul_nonneg (pow_nonneg a₂ _) a₁,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a₂ (joint_small n h u) j) a₁⟩

theorem filter_bounds (n : 1024 ≤ N) {j : ℕ} (r₀ : j ≠ 0) :
    filteredNet j N ≤ both N ∧ both N - filteredNet j N ≤ (1/64)^j * negativeMass N := by
  unfold both filteredNet negativeMass
  constructor
  · exact sum_le_sum (fun _ h => sub_nonneg.mp (control_single n (mem_filter.mp h).1 r₀).1)
  · rw [←sum_sub_distrib,mul_sum]
    exact sum_le_sum (fun _ h => (control_single n (mem_filter.mp h).1 r₀).2)

theorem filtered_reduction (n : 1024 ≤ N) (g : 10 ≤ Real.log N)
    {j : ℕ} (r₀ : j ≠ 0) (u : priceBudget N < 2 * filteredNet j N) :
    threshold N < centralMass N := by
  have w := mul_le_mul_of_nonneg_left (filter_bounds n r₀).1 (by norm_num : (0:ℝ) ≤ 2)
  exact lt_of_not_ge fun v => u.not_ge (w.trans (thin_pair_price n g v))

theorem original_of_filtered
    (u : ∀ᶠ N : ℕ in atTop, Even N → LocalGRH N →
      ∃ j : ℕ, j ≠ 0 ∧ priceBudget N < 2 * filteredNet j N) : Original := by
  apply original_of_bidirectional_bound
  filter_upwards [u,eventually_ge_atTop 1024] with N h n
  intro ev hg
  obtain ⟨j,hj,r⟩ := h ev hg
  exact r.trans_le (mul_le_mul_of_nonneg_left (filter_bounds n hj).1 (by norm_num))

#print axioms joint_small
#print axioms control_single
#print axioms filter_bounds
#print axioms filtered_reduction
#print axioms original_of_filtered

end ZwsAudit
end
