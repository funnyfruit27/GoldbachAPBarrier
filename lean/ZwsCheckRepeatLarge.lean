import ZwsCheckPositiveSpread

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Repeat
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def quota (n r : ℕ) := sigma n * ((n:ℝ)/r)
def full (n : ℕ) := (slopes n).filter fun r =>
  (1+1/4096) * predicted n r + quota n r / 1000000000 < actualRow n r

theorem quota_nn (n r : ℕ) : 0 ≤ quota n r := by
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos n
  unfold quota
  positivity

theorem quota_pos (hn : 1 ≤ n) (hr : 1 ≤ r) : 0 < quota n r := by
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos n
  unfold quota
  positivity

theorem full_sub (n : ℕ) : full n ⊆ exceptional n := by
  intro r hr
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨h1,by linarith only [h2,quota_nn n r]⟩

theorem slope_mass :
    ∀ᶠ n : ℕ in atTop, harm (slopes n) ≤ 1600000 := by
  filter_upwards [band_harm,eventually_ge_atTop 1,
    logNatTop.eventually (eventually_gt_atTop 1)] with n ht hn hl
  have he : Real.log n * harm (slopes n) ≤ ∑ _j ∈ indices n, (530000:ℝ) := by
    rw [← partition_harm (Subset.refl (slopes n)),mul_sum]
    exact sum_le_sum fun j _ => ht (2^j) (one_le_pow₀ (by decide : 1 ≤ 2))
      _ (filter_subset _ _) (into_band (Subset.refl (slopes n)) j)
  rw [sum_const,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans hl)
  linarith only [he,index_bound hn hl.le,hl]

theorem weight_sum (n : ℕ) (S : Finset ℕ) :
    (∑ r ∈ S, quota n r) = sigma n * n * harm S := by
  rw [harm,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [quota,div_eq_mul_inv,mul_assoc]

theorem quota_total :
    ∀ᶠ n : ℕ in atTop, Even n → ∑ r ∈ slopes n, quota n r ≤ 14400000 * bench n := by
  filter_upwards [slope_mass,eventually_ge_atTop 72] with n hh hn
  intro ev
  have hs := zero_le_one.trans (sigma_ge (by omega) ev)
  rw [weight_sum,bench]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hs (Nat.cast_nonneg n)),
    mul_le_mul_of_nonneg_right (mid_width hn) hs]

#print axioms slope_mass
#print axioms quota_total

end ZwsAudit.Repeat
end
