import ZwsCheckPrimeMarkPulseMain
import ZwsCheckEvery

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

def loss (n D H : ℕ) := duoBill n D H - duoBase n D H
def centerDeficit (n : ℕ) := capacityAt n / 4 - n*centralMass n

lemma loss_rate (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |loss n D H - centerDeficit n| ≤ ε * logUnit n A := by
  filter_upwards [duo_rate g ha A he] with n hn ev D hd H hh
  have hx := hn ev D hd H hh
  rw [loss,centerDeficit,abs_le]
  unfold duoExcess trueExcess at hx
  constructor <;> linarith only [abs_le.mp hx]

lemma loss_pair {a b : ℕ} (hb : b < n) :
    |exactPairs n a b - ∑ p ∈ Windows.actualPairs n a b, log p * log (n-p:ℕ)| ≤ log n^2 := by
  have h0 : 0 ≤ log n := log_nn n
  rw [half_character,← Windows.sum_actual,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ p ∈ Ioc a b, if p=n/2 then log n^2 else 0) (sum_le_sum ?_) ?_
  · intro p hp
    rw [Windows.actual,pairValue]
    split
    next he =>
      have hv : p = n/2 := by omega
      rw [← he,ite_eq_left hv,sub_zero,← sq,abs_of_nonneg (sq_nonneg _)]
      have ht : 0 ≤ theta p := (Windows.prime_bounds p).1
      have hh : theta p ≤ log n := by
        rw [theta]
        split
        · exact log_order ((mem_Ioc.mp hp).2.trans hb.le)
        exact h0
      exact pow_le_pow_left₀ ht hh 2
    rw [sub_self,abs_zero]
    split <;> positivity
  rw [sum_ite_eq']
  split <;> simp [sq_nonneg]

lemma loss_diag (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → log n ^ 2 ≤ ε * logUnit n A := by
  filter_upwards [eventually_ge_atTop 2,logs_small (2+A) (1/ε) (by norm_num : (0:ℝ)<1),
    logNatTop.eventually (eventually_gt_atTop 0)] with n hn hh hl ev
  rw [pow_add,rpow_one,div_mul_eq_mul_div,one_mul,div_le_iff₀ he] at hh
  rw [logUnit,capacityAt,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right (sigma_ge hn ev) (by positivity : 0 ≤ (n:ℝ)*ε)]

#print axioms loss_rate
#print axioms loss_pair
#print axioms loss_diag

end ZwsAudit.PrimeMark
end
