import ZwsCheckMirrorDiagonal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/-- There is a sufficient condition which asks for just one high-mass
true-prime bin. The converse below holds with slack at every even modulus,
even without assuming a failure of the central test. -/
theorem at_k :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      let m := ZwsAudit.k n
      ((∃ i, 11/10000*scale n m < pairs n m i) → escape n m D (1/1000)) ∧
      (escape n m D (1/1000) → ∃ i, 9/10000*scale n m < pairs n m i) ∧
      (escape n m D (1/1000) → threshold n < centralMass n) := by
  filter_upwards [escape_bounds 2 (by norm_num : (0:ℝ)<1/10000),one_prime_direction] with D s t
  filter_upwards [s,t,Sampling.log_nat_top.eventually (eventually_ge_atTop 1)]
    with n h g l ev
  obtain ⟨a,b⟩ := size_k l
  obtain ⟨v,w⟩ := h ev _ a b (1/1000)
  rw [show (1:ℝ)/1000+1/10000=11/10000 by norm_num] at v
  rw [show (1:ℝ)/1000-1/10000=9/10000 by norm_num] at w
  refine ⟨v,w,?_⟩
  rintro ⟨z,k⟩
  apply g ev
  refine ⟨z,not_le.mpr ?_⟩
  unfold scale charge at k
  rw [show (1:ℝ)-1/1000=999/1000 by norm_num,←mul_assoc] at k
  exact k

#print axioms reconstruction
#print axioms weighted_sw
#print axioms part_tail
#print axioms series_bound
#print axioms all_profiles
#print axioms weighted_minor
#print axioms variation_packet
#print axioms tiny_sum
#print axioms count_loss
#print axioms all_k
#print axioms weighted_prime
#print axioms prime_k
#print axioms independent_k
#print axioms many_independent
#print axioms diagonal
#print axioms escape_bounds
#print axioms at_k
#print axioms original_of_one_prime_direction

end ZwsAudit.Mirror
end
