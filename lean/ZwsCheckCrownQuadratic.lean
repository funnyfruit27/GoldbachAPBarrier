import ZwsCheckCrownPairs

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma square_sum (U W : Finset ℕ) (Q : ℕ) :
    ∑ p ∈ U, quantity W Q p ^ 2 =
    ∑ S ∈ W.powerset, ∑ T ∈ W.powerset, ∑ p ∈ U, present Q p S * present Q p T := by
  simp only [quantity,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..

theorem quantity_price (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n)
    (hg : ∀ p ∈ U, Twins.both n z p) (hq : Q^4 ≤ n) :
    ∑ p ∈ U, quantity (later z n) Q p ^ 2 ≤
      Twins.scale n z * reciprocalMass (later z n) := by
  rw [square_sum,reciprocalMass,mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [mul_sum]
  exact sum_le_sum fun T hT => pair_cap hn ev hz hy hg hq
    (fun q hq => later_prime _ _ q (mem_powerset.mp hS hq))
    (fun q hq => later_prime _ _ q (mem_powerset.mp hT hq))

#print axioms square_sum
#print axioms quantity_price

end ZwsAudit.Crown
end
