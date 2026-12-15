import ZwsCheckPivotFactor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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

theorem diagonal (f : ℕ → ℝ) (Q : ℕ) :
    gcdForm f Q = ∑ a ∈ Icc 1 Q, (a.totient:ℝ) * columnAt f Q a ^ 2 := by
  calc
    _ = ∑ d ∈ Icc 1 Q, ∑ a ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q,
        (a.totient:ℝ) * (ray f a d * ray f a e) := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ he => single_kernel f hd he
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sq,columnAt,sum_mul,mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum,mul_sum]

lemma form_nonneg (f : ℕ → ℝ) (Q : ℕ) : 0 ≤ gcdForm f Q := by
  rw [diagonal]
  exact sum_nonneg (fun a _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

lemma diagonal_words (z Q : ℕ) (b : Bool) :
    gcdForm (coefAt z b) Q =
      ∑ a ∈ words z Q, (a.totient:ℝ) * columnAt (coefAt z b) Q a ^ 2 := by
  rw [diagonal]
  symm
  refine sum_subset (filter_subset ..) ?_
  intro a ha hz
  rw [ray_zero ha b hz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

#print axioms diagonal
#print axioms form_nonneg
#print axioms diagonal_words

end ZwsAudit.Pivot
end
