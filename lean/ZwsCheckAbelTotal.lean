import ZwsCheckAbelFee

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma need_small (z X : ℕ) :
    (∑ p ∈ Nat.primesLE X, if p ≤ z then 2*primeWeight p else 0) ≤ 2*weightSum z := by
  rw [← sum_filter,← mul_sum,weightSum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    (fun p _ _ => wt_nn p)) (by norm_num)
  intro p hp
  obtain ⟨hx,hz⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨hz,Nat.prime_of_mem_primesLE hx⟩

lemma need_prime (z X : ℕ) (ha : 1 ≤ a) :
    (∑ p ∈ Nat.primesLE X, if p ∈ a.primeFactors then 2/(z:ℝ)*log p else 0) ≤
      2/(z:ℝ)*log a := by
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (Sieve.log_dvd ha fun _ hp => (mem_filter.mp hp).2)
    (by positivity)

lemma adjustment (hz : 4 ≤ z) (ha : 1 ≤ a) (X : ℕ) :
    |∑ p ∈ Nat.primesLE X, primeWeight p * adjust (Crown.screen z*a) X p| ≤
      2*weightSum z + 2/(z:ℝ)*log a + 2/(z:ℝ)*weightSum X := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ hp =>
    local_demand hz ha (Nat.prime_of_mem_primesLE hp) X)).trans ?_)
  simp only [demand,sum_add_distrib]
  exact add_le_add (add_le_add (need_small ..) (need_prime _ _ ha))
    (le_of_eq (mul_sum ..).symm)

#print axioms need_small
#print axioms need_prime
#print axioms adjustment

end ZwsAudit.Abel
end
