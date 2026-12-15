import ZwsCheckSweepEntry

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

lemma div_inter (m e d : ℕ) :
    divides (e.lcm d) m = divides e m * divides d m := by
  by_cases h : e ∣ m <;> by_cases hu : d ∣ m <;>
    simp [divides,Nat.lcm_dvd_iff,h,hu]

def column (n a b Q : ℕ) (A : Basket) (v : ℕ × ℕ) :=
  ∑ p ∈ arena n a b, flag n p v * baseValue n Q p * duplex n p (packet A)

lemma unfold_column (n a b Q : ℕ) (A : Basket) (v : ℕ × ℕ) :
    column n a b Q A v = ∑ S ∈ A, ∑ T ∈ A, atomAt n a b Q v S T := by
  conv_rhs => rw [sum_comm]
  simp only [column,flag,atomAt,duplex,packet,bothAt,sum_mul,mul_sum,div_inter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun p _ => by ring

def roughTest (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n a b : ℕ) (A : Basket) :=
  testSum F w n (arena n a b) fun p =>
    baseValue n (standard n) p * duplex n p (packet A)

lemma unfold_test (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n a b : ℕ) (A : Basket) :
    roughTest F w n a b A = ∑ v ∈ F, w v * column n a b (standard n) A v := by
  simp only [roughTest,testSum,testAt,column,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

#print axioms unfold_column
#print axioms unfold_test

end ZwsAudit.Sweep
end
