import ZwsCheckCrownSlice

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

lemma roster_eq (n i j a b M K : ℕ) :
    flagged n i j a b M K = ∑ p ∈ kept n i j a b,
      gate M p * gate K (n-p) * modelValue n p := by
  rw [flagged,roster,chosen,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold Rougher.gate
  split_ifs <;> simp_all only [and_self,zero_mul,one_mul] <;> tauto

lemma offset (hw : Piece n a b) (hy : 1 ≤ border n i)
    (hm : smoothAt (border n i) M) (hk : smoothAt (border n i) K) (j : ℕ) :
    flagged n i j a b M K - tally n i j a b =
      testSum (box (Twins.cut n i) (radius n i) (radius n i))
        (multiplier M K) n (kept n i j a b) (modelValue n) := by
  rw [roster_eq,tally,testSum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [criterion hw hp hy hm hk]
  ring

lemma screened (hw : Piece n a b) (hy : 1 ≤ border n i)
    (h : distribution n i j 5 a b ε)
    (hm : smoothAt (border n i) M) (hk : smoothAt (border n i) K) :
    |flagged n i j a b M K - tally n i j a b| ≤ ε * capacityAt n := by
  rw [offset hw hy hm hk j]
  exact h _ _ (box_ok (radius_price n i)) (disk_ok _ _ _)

#print axioms roster_eq
#print axioms offset
#print axioms screened

end ZwsAudit.Crown
end
