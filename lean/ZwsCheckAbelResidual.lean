import ZwsCheckAbelSecond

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

def discrepancy (M X : ℕ) :=
  ∑ d ∈ Icc 1 X, Zero.clean M d / d * (log X - log d - weightSum (X/d))

def adjust (M X p : ℕ) :=
  sm M (X/p) + Zero.clean M p * sm (M*p) (X/p)

theorem abel_identity (M X : ℕ) :
    log X * sm M X = discrepancy M X +
      ∑ p ∈ Nat.primesLE X, primeWeight p * adjust M X p := by
  simp only [adjust,mul_add,sum_add_distrib,← prime_switch,← shift_weight]
  unfold discrepancy firstLog
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_mul]
  unfold sm harmonicSum
  ring

lemma clean_word (hd : d ∈ Icc 1 X) (hc : Zero.clean (Crown.screen z * a) d ≠ 0) :
    d ∈ words z X := by
  unfold Zero.clean at hc
  split at hc
  · rename_i ht
    refine mem_filter.mpr ⟨hd,?_,Crown.screen_pass (Nat.coprime_mul_iff_right.mp ht).1⟩
    by_contra h
    exact hc (by simp [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h])
  exact False.elim (hc rfl)

lemma disc_bound (z a X : ℕ) :
    |discrepancy (Crown.screen z * a) X| ≤ toll * ∑ d ∈ words z X, (d:ℝ)⁻¹ := by
  rw [mul_sum,words,sum_filter,discrepancy]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  by_cases h : Zero.clean (Crown.screen z * a) d = 0
  · rw [h,zero_div,zero_mul,abs_zero]
    have := toll_pos
    split <;> positivity
  have hw := (mem_filter.mp (clean_word hd h)).2
  rw [ite_eq_left hw,abs_mul,abs_div,Nat.abs_cast,mul_comm toll]
  have hp := toll_pos
  exact mul_le_mul ((div_le_div_of_nonneg_right (clean_small _ _) (Nat.cast_nonneg d)).trans_eq
    (one_div _)) (first_scaled hd) (by positivity) (by positivity)

#print axioms abel_identity
#print axioms clean_word
#print axioms disc_bound

end ZwsAudit.Abel
end
