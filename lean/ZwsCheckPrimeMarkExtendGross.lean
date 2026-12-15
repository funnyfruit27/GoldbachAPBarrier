import ZwsCheckPrimeMarkExtendSum
import ZwsCheckPrimeMarkExtendValid

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

def gross (n Q K D E R : ℕ) (C : ℝ) :=
  ∑ r ∈ Icc 1 D, ∑ q ∈ outerPrimes R E, fullPrice n Q K r q C

def totalSpill (n K D E R : ℕ) :=
  ∑ r ∈ Icc 1 D, ∑ q ∈ outerPrimes R E, spill n K r q

def amplify (n : ℕ) := toll n * n * (2 * log n)

lemma price_split (n Q K r q : ℕ) (C : ℝ) :
    fullPrice n Q K r q C = Marked.jointCost n Q + amplify n * spill n K r q +
      if r=1 then axisPrice n C else 0 := by
  unfold fullPrice Marked.jointCost rawPrice adjusted amplify
  ring

lemma full_nn (n Q K r q : ℕ) (hc : 0 ≤ C) : 0 ≤ fullPrice n Q K r q C := by
  apply add_nonneg (raw_price_nn ..)
  split
  · exact axis_nn _ hc
  · exact le_rfl

lemma area_cost (n Q K D E R : ℕ) (hc : 0 ≤ C) :
    gross n Q K D E R C ≤ D * (E:ℝ) * Marked.jointCost n Q +
      amplify n * totalSpill n K D E R + E * axisPrice n C := by
  let W := outerPrimes R E
  have hw : (W.card:ℝ) ≤ E := Nat.cast_le.mpr (outerPrimes_size ..)
  have ht : (∑ r ∈ Icc 1 D, ∑ _q ∈ W, if r=1 then axisPrice n C else 0) ≤ E * axisPrice n C := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (axis_nn _ hc))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum (fun _ _ => ?_)
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact axis_nn _ hc
  simp only [gross,price_split,sum_add_distrib,← mul_sum,totalSpill]
  refine add_le_add (add_le_add ?_ le_rfl) ht
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    (joint_nn ..)

#print axioms price_split
#print axioms full_nn
#print axioms area_cost

end ZwsAudit.PrimeMark
end
