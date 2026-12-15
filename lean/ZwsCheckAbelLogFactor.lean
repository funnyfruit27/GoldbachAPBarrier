import ZwsCheckAbelWindow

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

def sm (M X : ℕ) := harmonicSum (Zero.clean M) X
def firstLog (M X : ℕ) := ∑ d ∈ Icc 1 X, Zero.clean M d / d * log d

lemma sm_basic (M X : ℕ) : |sm M X| ≤ 2 := Pivot.mertens _ _

lemma weighted_factors (M : ℕ) (hd : d ∈ Icc 1 X) :
    Zero.clean M d / d * log d = ∑ p ∈ Nat.primesLE X, log p * ray (Zero.clean M) p d := by
  have hi : (Nat.primesLE X).filter (· ∣ d) = d.primeFactors := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hd
    ext p
    simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2,h.2,by omega⟩,fun h => ⟨⟨(Nat.le_of_dvd ha h.2.1).trans hb,
      h.1⟩,h.2.1⟩⟩
  simp only [ray,mul_ite,mul_zero,← sum_filter,hi,← sum_mul,Sieve.log_factors]
  by_cases hs : Squarefree d
  · rw [Nat.prod_primeFactors_of_squarefree hs,mul_comm]
  have he : Zero.clean M d = 0 := by
    simp [Zero.clean,mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  rw [he,zero_div,zero_mul,mul_zero]

lemma prime_switch (M X : ℕ) :
    firstLog M X = ∑ p ∈ Nat.primesLE X,
      primeWeight p * (Zero.clean M p * sm (M*p) (X/p)) := by
  unfold firstLog
  rw [sum_congr rfl (fun d hd => weighted_factors M hd),sum_comm]
  refine sum_congr rfl (fun p hp => ?_)
  rw [← mul_sum,← columnAt,ray_eq _ _ (Nat.prime_of_mem_primesLE hp).pos]
  unfold sm primeWeight
  ring

#print axioms sm_basic
#print axioms weighted_factors
#print axioms prime_switch

end ZwsAudit.Abel
end
