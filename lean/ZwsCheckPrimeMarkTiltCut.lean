import ZwsCheckPrimeMarkLawMain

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

/-- The enlarged exponent is chosen so that the marginal capacity tends to 8/5. -/
def tiltPower := 5 * exp (-Real.eulerMascheroniConstant) / 8

lemma gamma_small : Real.eulerMascheroniConstant < log 2 - 1/15 := by
  have hh := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16
  have ht : Real.eulerMascheroniSeq' 16 = 2436559/720720 - log 16 := by
    rw [Real.eulerMascheroniSeq']
    norm_num
  rw [ht,show (16:ℝ) = 2^4 from by norm_num,Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,Real.log_two_gt_d9]

theorem tilt_third : 1/3 < tiltPower := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (16:ℝ)/15)
  have h2 : exp (-Real.eulerMascheroniConstant) > 8/15 := by
    rw [gt_iff_lt,← Real.log_lt_iff_lt_exp (by norm_num),show (8:ℝ)/15 = (16/15)/2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    linarith only [h1,gamma_small]
  unfold tiltPower
  linarith

theorem tilt_edge : cutEdge < tiltPower ∧ tiltPower < 2*cutEdge := by
  unfold tiltPower cutEdge
  constructor <;> linarith only [exp_pos (-Real.eulerMascheroniConstant)]

lemma tilt_scale : lawScale tiltPower = 8/5 := by
  unfold lawScale tiltPower
  field_simp

#print axioms gamma_small
#print axioms tilt_third
#print axioms tilt_edge
#print axioms tilt_scale

end ZwsAudit.PrimeMark
end
