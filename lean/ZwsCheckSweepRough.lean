import ZwsCheckSweepSavings

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def signedTest (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n : ℕ) (U : Finset ℕ) :=
  testSum F w n U (baseValue n (standard n))

lemma clipped_eq (hw : Piece n a b) (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (i : ℕ) :
    signedTest F w n (clipped n i a b) =
    testSum F w n (arena n a b) (fun p =>
      baseValue n (standard n) p * duplex n p (survival (cut n i))) := by
  rw [signedTest,testSum,clipped,sum_filter,testSum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_Ioo.mp (contained_all hw hp)
  split
  · rename_i h
    rw [pass_present h,mul_one]
  rename_i h
  rw [pass_absent ha hb h,mul_zero,mul_zero]

lemma fit_loss (ha : FitsAt n i C A) (hw : Piece n a b) (hf : Allowed n i k F)
    (hd : disk F w) :
    |roughTest F w n a b A - signedTest F w n (clipped n i a b)| ≤
      C * capacityAt n / (2:ℝ)^i := by
  rw [clipped_eq hw,roughTest,testSum,testSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (ha.loss _ (contained_all hw)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp1,hp2⟩ := mem_Ioo.mp (contained_all hw hp)
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,lossAt,mul_assoc]
  exact mul_le_mul_of_nonneg_right (test_price hf hd hp1 hp2) (by positivity)

#print axioms clipped_eq
#print axioms fit_loss

end ZwsAudit.Sweep
end
