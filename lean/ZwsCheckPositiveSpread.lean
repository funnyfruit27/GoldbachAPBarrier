import ZwsCheckPositiveDyadic

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def richScales (n : ℕ) := rich n (exceptional n)

theorem many_scales (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      Real.log n / 10000000000000000 < (richScales n).card := by
  filter_upwards [mass_budget,harmonic_gap g,logNatTop.eventually (eventually_gt_atTop 0)]
    with n h hh hl
  intro ev hc
  have he := h (exceptional n) (filter_subset _ _)
  have hs := hh ev hc
  unfold supportMass at hs
  unfold richScales
  linarith only [hl,he,mul_lt_mul_of_pos_left hs hl]

theorem scale_size (hj : j ∈ richScales n) :
    (2:ℝ)^j < 100000000000 * Real.log n * (occupants (exceptional n) j).card := by
  have hx := (mem_filter.mp hj).2
  have hp : exceptional n ⊆ slopes n := filter_subset _ _
  have he := harm_in (one_le_pow₀ (by decide : 1 ≤ 2)) (into_band hp j)
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  linarith only [mul_lt_mul_of_pos_left hx (by positivity : (0:ℝ) < 2^j),
    mul_le_mul_of_nonneg_left he (Real.log_natCast_nonneg n)]

theorem scale_route (g : Global)
    (h : ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n →
      ((richScales n).card:ℝ) ≤ Real.log n / 10000000000000000) : Sieve.Original := by
  apply goal_of_escape
  filter_upwards [many_scales g,h] with n ht hx
  intro ev hg
  exact lt_of_not_ge fun hc => (ht ev hc).not_ge (hx ev hg)

#print axioms many_scales
#print axioms scale_size
#print axioms scale_route

end ZwsAudit.Positive
end
