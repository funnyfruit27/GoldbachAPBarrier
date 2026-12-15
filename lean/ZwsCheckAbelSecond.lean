import ZwsCheckAbelLogFactor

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

lemma move_cut (hd : d ∈ Icc 1 X) :
    Nat.primesLE (X/d) = (Nat.primesLE X).filter (fun p => d ≤ X/p) := by
  obtain ⟨ha,_⟩ := mem_Icc.mp hd
  ext p
  simp only [mem_filter,Nat.mem_primesLE]
  by_cases hp : p.Prime
  · simp only [hp,and_true,Nat.le_div_iff_mul_le ha,Nat.le_div_iff_mul_le hp.pos,mul_comm p d]
    exact ⟨fun h => ⟨(Nat.le_mul_of_pos_left p ha).trans h,h⟩,And.right⟩
  simp [hp]

lemma shift_weight (M X : ℕ) :
    ∑ d ∈ Icc 1 X, Zero.clean M d / d * weightSum (X/d) =
      ∑ p ∈ Nat.primesLE X, primeWeight p * sm M (X/p) := by
  have he (d : ℕ) (hd : d ∈ Icc 1 X) :
      Zero.clean M d / d * weightSum (X/d) =
        ∑ p ∈ Nat.primesLE X, primeWeight p * (if d ≤ X/p then Zero.clean M d / d else 0) := by
    rw [weightSum,move_cut hd,sum_filter,mul_sum]
    exact sum_congr rfl fun p _ => by split <;> ring
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum,← sum_filter]
  have hu : (Icc 1 X).filter (· ≤ X/p) = Icc 1 (X/p) := by
    ext d
    simp only [mem_filter,mem_Icc]
    have := Nat.div_le_self X p
    omega
  rw [hu]
  rfl

#print axioms move_cut
#print axioms shift_weight

end ZwsAudit.Abel
end
