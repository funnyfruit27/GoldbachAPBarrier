import ZwsCheckPrimeMarkShape
import ZwsCheckPrimeMarkUniform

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

def firstConst : ℝ := mConst * slope

lemma firstConst_eq : firstConst = 256 * exp (-Real.eulerMascheroniConstant) / 207 := by
  unfold firstConst slope mConst
  ring

lemma firstConst_pos : 0 < firstConst := mul_pos mConst_pos slope_pos

lemma balance_width (hv : v ≤ i) : (2:ℝ)^i * widthAt v = 2^(i-v) := by
  rw [widthAt,← mul_div_assoc,mul_one,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hv]

lemma width_mono (hv : v ≤ i) : widthAt i ≤ widthAt v :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hv)

lemma merge_error (hv : v ≤ i) (hC : 0 < C) (hT : 0 ≤ T)
    (hα : |α - mConst*2^i*T*β| ≤ C*((β+widthAt i)*T))
    (hh : |β - slope*widthAt v| ≤ 100*widthAt v^2) (hm : β ≤ 8*widthAt v) :
    |α - firstConst*2^(i-v)*T| ≤ (9*C+100*mConst)*2^(i-v)*widthAt v*T := by
  have hw := width_pos v
  have hc := mConst_pos
  have ha : β+widthAt i ≤ 9*2^(i-v)*widthAt v := by
    have hu : (1:ℝ) ≤ 2^(i-v) := one_le_pow₀ (by norm_num)
    linarith only [hm,width_mono hv,mul_le_mul_of_nonneg_right hu hw.le]
  have ht := hα.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hT) hC.le)
  refine (abs_sub_le _ (mConst*2^i*T*β) _).trans ?_
  rw [show firstConst*2^(i-v)*T = mConst*2^i*T*(slope*widthAt v) by
    rw [← balance_width hv,firstConst];ring,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ mConst*2^i*T)]
  have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ mConst*2^i*T by positivity)
  rw [← balance_width hv] at ht ⊢
  linarith only [hk,ht]

#print axioms firstConst_eq
#print axioms firstConst_pos
#print axioms balance_width
#print axioms width_mono
#print axioms merge_error

end ZwsAudit.PrimeMark
end
