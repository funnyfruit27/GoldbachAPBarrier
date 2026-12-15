import ZwsCheckMirrorMass

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def bad (n m : ℕ) (δ : ℝ) := (univ : Finset (Fin m)).filter
  (fun i => δ * singularSeries n * width n m < points n m i)
def avoids (n m : ℕ) (δ : ℝ) (z : Fin m → ℂ) := ∀ i ∈ bad n m δ, z i = 0

theorem raw_count (n m : ℕ) (δ : ℝ) :
    (bad n m δ).card * (δ * singularSeries n * (width n m:ℝ)) ≤ weighted n (topEnd n) := by
  have h : (∑ _i ∈ bad n m δ, δ*singularSeries n*width n m) ≤ ∑ i, points n m i := by
    refine (sum_le_sum (g:=points n m) (s:=bad n m δ) fun i h => (mem_filter.mp h).2.le).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => points_nn ..
  simpa only [sum_const,nsmul_eq_mul] using h.trans (total_points n m)

theorem count_loss (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, centralMass n ≤ threshold n → ∀ m : ℕ, 1 ≤ m → 16*m ≤ n →
      5000*(ZwsAudit.k n:ℝ) * δ * (bad n m δ).card ≤ m := by
  filter_upwards [tiny_sum] with n c t m a u
  have v := (raw_count n m δ).trans (c t)
  have z := kp n
  rw [le_div_iff₀ (by positivity)] at v
  have p := singularSeries_pos n
  have b : (n:ℝ) ≤ 16*m*(width n m:ℝ) := by exact_mod_cast width_est a u
  have g : 0 < (width n m:ℝ) := by exact_mod_cast width_pos a u
  apply le_of_mul_le_mul_left _ (show 0 < 16*singularSeries n*(width n m:ℝ) by positivity)
  linarith only [v,mul_le_mul_of_nonneg_left b p.le]

theorem exact_net {δ : ℝ} {z : Fin m → ℂ} (h : avoids n m δ z) :
    whole n (packet n m z) ≤ δ * singularSeries n * power n (packet n m z) := by
  rw [whole_packet,power_packet]
  calc
    _ ≤ ∑ i, ‖z i‖^2 * (δ * singularSeries n * width n m) := by
      refine sum_le_sum fun i _ => ?_
      by_cases a : i ∈ bad n m δ
      · simp [h i a]
      have b : points n m i ≤ δ * singularSeries n * width n m :=
        le_of_not_gt fun u => a (mem_filter.mpr ⟨mem_univ _,u⟩)
      exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = _ := by rw [←sum_mul];unfold strength; ring

#print axioms count_loss
#print axioms exact_net

end ZwsAudit.Mirror
end
