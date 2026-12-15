import ZwsCheckPrimeMarkLedgers
import ZwsCheckPrimeMarkRightRest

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

def precisionAt (l : ℕ) := Crown.unitRate (primaryLevel l + (11*l+14))

lemma precision_pos (l : ℕ) : 0 < precisionAt l := Crown.rate_pos _

lemma precision_lt (l : ℕ) : precisionAt l < 1 := by
  unfold precisionAt Crown.unitRate
  exact (div_lt_one (by positivity)).mpr
    (one_lt_pow₀ (by norm_num) (by omega))

lemma gap_ratio (l : ℕ) (C T : ℝ) :
    8 / precisionAt l * (C*Crown.unitRate (residueLevel l)*T) =
      (8*C)/2^l * 2^primaryLevel l * T := by
  have hx : residueLevel l = l+(11*l+14) := by unfold residueLevel;omega
  rw [precisionAt,Crown.unitRate,Crown.unitRate,hx,pow_add,pow_add (2:ℝ) l (11*l+14)]
  field_simp

lemma low_spend (hC : ∀ U ⊆ shortGroup n l j,
      -∑ p ∈ U, gain n l p ≤ C/2^l * 2^primaryLevel l*capacityAt n) :
    (∑ V ∈ fullKeys n l j, lowCharge n l j V) ≤ C/2^l * 2^primaryLevel l * capacityAt n :=
  (expense_all n l j).trans (hC _ (filter_subset ..))

lemma ledger_fee (hg : wobble n l j (quota l) ≤ C*Crown.unitRate (residueLevel l)*capacityAt n) :
    (8 / precisionAt l) * wobble n l j (quota l) ≤
      (8*C)/2^l * 2^primaryLevel l * capacityAt n := by
  have ht := precision_pos l
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 8/precisionAt l)).trans_eq
    (gap_ratio l C _)

#print axioms precision_pos
#print axioms precision_lt
#print axioms gap_ratio
#print axioms low_spend
#print axioms ledger_fee

end ZwsAudit.PrimeMark
end
