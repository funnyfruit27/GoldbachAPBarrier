import ZwsCheckPositiveWitness

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def harm (S : Finset ℕ) := ∑ r ∈ S, (r:ℝ)⁻¹

theorem harm_le (hs : 0 < small n) :
    harm (exceptional n) ≤ (exceptional n).card / (small n:ℝ) := by
  rw [harm,div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr => ?_
  exact inv_anti₀ (by exact_mod_cast hs : (0:ℝ) < small n)
    (Nat.cast_le.mpr (slope_far (mem_filter.mp hr).1).le)

theorem weak_harmonic (hn : 72 ≤ n) (ev : Even n)
    (hx : (49/100)*bench n < ∑ r ∈ exceptional n, actualRow n r) :
    1/20 < Real.log n^2 * harm (exceptional n) := by
  have he : (∑ r ∈ exceptional n, actualRow n r) ≤
      (Real.log n ^ 2 * (n:ℝ)) * harm (exceptional n) := by
    rw [harm,mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [mul_assoc,← div_eq_mul_inv]
    exact single_bound _ _ _ _ _
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hx,he,hp,bench_lower hn ev]

theorem many (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      (small n:ℝ)/(20*Real.log n^2) < (exceptional n).card := by
  filter_upwards [positive_mass g,eventually_ge_atTop 72,small_limit.eventually
    (eventually_gt_atTop 0),logNatTop.eventually (eventually_gt_atTop 0)] with n h hn hs hl
  intro ev hc
  have hi := (weak_harmonic hn ev (h ev hc)).trans_le
    (mul_le_mul_of_nonneg_left (harm_le (by exact_mod_cast hs : 0 < small n)) (sq_nonneg _))
  rw [← mul_div_assoc,lt_div_iff₀ hs] at hi
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hi]

#print axioms weak_harmonic
#print axioms many

end ZwsAudit.Positive
end
