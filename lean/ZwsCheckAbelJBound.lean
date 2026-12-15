import ZwsCheckAbelTicket

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma firstLog_square (M X : ℕ) :
    firstLog M X^2 ≤ weightSum X *
      ∑ p ∈ Nat.primesLE X, primeWeight p * sm (M*p) (X/p)^2 := by
  rw [prime_switch,weightSum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => wt_nn p)
    (fun p _ => mul_nonneg (wt_nn p) (sq_nonneg _)) ?_
  intro p _
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (clean_small M p) 2
  rw [sq_abs,one_pow] at h1
  rw [mul_pow,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
    (sq_nonneg _)) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)

theorem log_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n a X : ℕ}, Room z n → 1 ≤ a → 1 ≤ X → a*X ≤ n →
      firstLog (Crown.screen z*a) X^2 ≤ C * log n * log z := by
  obtain ⟨K,hK,h⟩ := average
  have ht := toll_pos
  refine ⟨(1+toll)*K,by positivity,?_⟩
  intro z n a X r ha hx hu
  have hh := (Nat.le_mul_of_pos_left _ ha).trans hu
  have hl := r.one.trans (log_order r.small)
  have hr := r.pos
  have hf : weightSum X ≤ (1+toll)*log n := by
    linarith only [(abs_le.mp (first_prime hx)).2,log_order hh,le_mul_of_one_le_right ht.le hl]
  refine (firstLog_square _ _).trans ?_
  refine (mul_le_mul hf (h r ha hu) (sum_nonneg fun _ _ => mul_nonneg (wt_nn _) (sq_nonneg _))
    (by positivity)).trans_eq ?_
  ring

#print axioms firstLog_square
#print axioms log_bounded

end ZwsAudit.Abel
end
