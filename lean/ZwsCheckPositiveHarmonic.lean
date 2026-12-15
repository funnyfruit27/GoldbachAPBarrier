import ZwsCheckPositivePoint

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def supportMass (n : ℕ) := harm (exceptional n)

theorem weighted_size (h : ∀ r ∈ slopes n, actualRow n r ≤
      540000000 * sigma n * ((n:ℝ)/r)) :
    (∑ r ∈ exceptional n, actualRow n r) ≤
      540000000 * sigma n * n * supportMass n := by
  rw [supportMass,harm,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_assoc _ (n:ℝ),← div_eq_mul_inv]
  exact h r (mem_filter.mp hr).1

theorem harmonic_gap (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      1/10000000000 < supportMass n := by
  filter_upwards [pointwise,positive_mass g,eventually_ge_atTop 72] with n hh hx hn
  intro ev hc
  have he := (hx ev hc).trans_le (weighted_size (hh ev))
  have hs : 0 < sigma n := zero_lt_one.trans_le (sigma_ge (by omega) ev)
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := mul_pos hs hp
  apply lt_of_mul_lt_mul_left _ hr.le
  unfold bench at he
  linarith only [he,hr,mul_le_mul_of_nonneg_right (mid_width hn) hs.le]

theorem many_strong (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      (small n:ℝ)/10000000000 < (exceptional n).card := by
  filter_upwards [harmonic_gap g,small_limit.eventually (eventually_gt_atTop 0)] with n hh hs
  intro ev hc
  have ht := (hh ev hc).trans_le (harm_le (by exact_mod_cast hs : 0 < small n))
  rw [lt_div_iff₀ hs] at ht
  linarith only [ht]

theorem harmonic_route (g : Global)
    (h : ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → supportMass n ≤ 1/10000000000) :
    Sieve.Original := by
  apply goal_of_escape
  filter_upwards [harmonic_gap g,h] with n ht hx
  intro ev hg
  exact lt_of_not_ge fun hc => (ht ev hc).not_ge (hx ev hg)

#print axioms harmonic_gap
#print axioms many_strong
#print axioms harmonic_route

end ZwsAudit.Positive
end
