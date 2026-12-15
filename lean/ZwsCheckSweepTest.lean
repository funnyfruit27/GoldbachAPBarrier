import ZwsCheckSweepMarks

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

def testAt (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n p : ℕ) :=
  ∑ v ∈ F, w v * flag n p v

def disk (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) := ∀ v ∈ F, |w v| ≤ 1

lemma test_price (ha : Allowed n i k F) (hw : disk F w) (hp : 0 < p) (ht : p < n) :
    |testAt F w n p| ≤ duplex n p (spanCost (cut n i)) := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum ?_) (flags_price ha.valid hp ht))
  exact fun v hv => by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (hw _ hv)

def testSum (F : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n : ℕ) (U : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ U, testAt F w n p * f p

def variation (F : Finset (ℕ × ℕ)) (n : ℕ) (U : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ v ∈ F, |∑ p ∈ U, flag n p v * f p|

lemma by_tests (h : ∀ w : ℕ × ℕ → ℝ, disk F w → |testSum F w n U f| ≤ C) :
    variation F n U f ≤ C := by
  let w := fun v => if 0 ≤ ∑ p ∈ U, flag n p v * f p then (1:ℝ) else -1
  have hd : disk F w := by
    intro v _
    unfold w
    split <;> norm_num
  have he : testSum F w n U f = variation F n U f := by
    simp only [testSum, testAt, sum_mul, variation,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum]
    unfold w
    split
    · rename_i h1;rw [one_mul,abs_of_nonneg h1]
    rename_i h1;rw [neg_one_mul,abs_of_neg (lt_of_not_ge h1)]
  exact he ▸ (le_abs_self _).trans (h w hd)

#print axioms test_price
#print axioms by_tests

end ZwsAudit.Sweep
end
