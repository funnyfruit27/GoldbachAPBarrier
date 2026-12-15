import ZwsCheckSweepNode

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma probe_cap (hx : node n i x) (hl : 0 < log n) (D : ℕ) :
    |probe n D x| ≤ factorCost i := by
  have ht := tau_small hx.1 hx.2.2.2.1 hx.2.2.2.2
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ ht)
  have hu : (x.divisors.card:ℝ) = ∑ _ ∈ x.divisors, (1:ℝ) := by simp
  rw [tau,hu]
  refine sum_le_sum fun d hd => ?_
  have hm := (Nat.le_of_dvd hx.1 (Nat.dvd_of_mem_divisors hd)).trans hx.2.1
  split <;> simp only [mul_zero,mul_one,abs_zero]
  · exact chip_abs hl hm
  exact zero_le_one

lemma first_compare (hx : node n i x) (hl : 0 < log n) (D : ℕ) :
    |probe n D x * log n - plain D x| ≤ factorCost i * log 4 := by
  have ht := tau_small hx.1 hx.2.2.2.1 hx.2.2.2.2
  have hc : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [probe,plain,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht hc))
  rw [tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d _ => ?_
  by_cases hd : d ≤ D
  · simp only [ite_eq_left hd,mul_one,chip,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hl.ne',
      ← mul_sub,sub_sub_sub_cancel_right,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans hx.gap
  simpa only [ite_eq_right hd,mul_zero,zero_mul,sub_zero,abs_zero] using hc

lemma compare_probe (hx : node n i x) (hy : node n i y) (hl : 0 < log n) (D : ℕ) :
    |probe n D x * log y - plain D x| ≤ 2 * (factorCost i * log 4) := by
  refine (abs_sub_le _ (probe n D x * log n) _).trans ?_
  rw [← mul_sub,abs_mul,abs_sub_comm (log y)]
  have h1 := cost_pos i
  exact (add_le_add (mul_le_mul (probe_cap hx hl D) hy.gap (abs_nonneg _) h1.le)
    (first_compare hx hl D)).trans_eq (two_mul _).symm

#print axioms compare_probe

end ZwsAudit.Sweep
end
