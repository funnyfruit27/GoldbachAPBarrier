import ZwsCheckRepeatLarge

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Repeat
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem full_budget (hn : 2 ≤ n) (ev : Even n) : gainOff n ≤
    (∑ r ∈ full n, actualRow n r) + (1/4096)*actualOff n +
      (∑ r ∈ slopes n, quota n r)/1000000000 := by
  rw [gainOff,full,sum_filter,actualOff,mul_sum,sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have ha : 0 ≤ actualRow n r := link_nn _ _ _ _ _
  have hq := quota_nn n r
  split
  · have hh : 0 ≤ predicted n r := ideal_nn hn ev (slope_info hr).1.le _ _ _
    linarith
  · by_cases hx : actualRow n r ≤ predicted n r <;> linarith

theorem full_supply (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      (48/100)*bench n < ∑ r ∈ full n, actualRow n r := by
  filter_upwards [forcing g,quota_total,eventually_ge_atTop 72] with n h hq hn
  intro ev hc
  obtain ⟨h1,h2⟩ := h ev hc
  linarith only [h1,h2,hq ev,full_budget (by omega) ev,bench_positive hn ev]

theorem full_harm (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      9/100000000000 < harm (full n) := by
  filter_upwards [full_supply g,pointwise,eventually_ge_atTop 72] with n hh ht hn
  intro ev hc
  have he : (∑ r ∈ full n, actualRow n r) ≤ 540000000 * ∑ r ∈ full n, quota n r := by
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [quota,← mul_assoc]
    exact ht ev r (mem_filter.mp hr).1
  have hs := zero_lt_one.trans_le (sigma_ge (by omega) ev)
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := (hh ev hc).trans_le he
  rw [weight_sum,bench] at h1
  apply lt_of_mul_lt_mul_left _ (mul_pos hs hp).le
  linarith only [h1,mul_pos hs hp,mul_le_mul_of_nonneg_right (mid_width hn) hs.le]

theorem full_rich (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      Real.log n / 10000000000000000 < (rich n (full n)).card := by
  filter_upwards [mass_budget,full_harm g,logNatTop.eventually (eventually_gt_atTop 0)]
    with n h hh hl
  intro ev hc
  have he := h (full n) (filter_subset _ _)
  linarith only [hl,he,mul_lt_mul_of_pos_left (hh ev hc) hl]

#print axioms full_supply
#print axioms full_harm
#print axioms full_rich

end ZwsAudit.Repeat
end
