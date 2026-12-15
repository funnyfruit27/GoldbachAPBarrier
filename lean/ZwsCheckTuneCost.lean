import ZwsCheckTuneNorm

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma div_cost (hn : 1 ≤ n) (hQ : Q ≤ n) (hq : q ∈ Icc 1 Q) :
    ∑ d ∈ q.divisors, (d:ℝ) ≤ Q * envelope n := by
  rw [← Nat.sum_div_divisors q (fun d => (d:ℝ))]
  have hh : ∑ d ∈ q.divisors, (d:ℝ)⁻¹ ≤ envelope n := by
    refine (sum_le_sum_of_subset_of_nonneg (Zero.div_range hq)
      (f:=fun t : ℕ => (t:ℝ)⁻¹) (by intros; positivity)).trans ?_
    exact (Balance.inverse_sum hn hQ).trans (env_big n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg Q))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← div_eq_mul_inv]
  exact Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hq).2) (by positivity))

lemma sum_weight (hn : 1 ≤ n) (hQ : Q ≤ n) :
    ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, |weight q d| ≤ Q * envelope n ^ 2 := by
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, Zero.coeff q * (Q * envelope n) := by
      refine sum_le_sum fun q hq => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_cost hn hQ hq) (coeff_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      rw [weight,abs_mul,abs_of_nonneg (coeff_nonneg _),abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Nat.cast_nonneg d) (Zero.mob_le _))
        (coeff_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      have := env_nn n
      exact (mul_le_mul_of_nonneg_right (level_upper hn hQ) (by positivity : 0 ≤ Q * envelope n)).trans_eq
        (by ring)

lemma block_bound {f : ℕ → ℝ} (hn : 1 ≤ n) (hQ : Q ≤ n) (hc : 0 ≤ C)
    (h : ∀ d ∈ Icc 1 Q, |f d| ≤ C) :
    |block Q f| ≤ Q * envelope n ^ 2 * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_weight hn hQ) hc)
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h d (Zero.div_range hq hd)) (abs_nonneg _)

lemma block_sub (Q : ℕ) (f g : ℕ → ℝ) :
    block Q f - block Q g = block Q (fun d => f d - g d) := by
  simp only [block,mul_sub,sum_sub_distrib]

lemma block_scale (Q : ℕ) (C : ℝ) (f : ℕ → ℝ) :
    C * block Q f = block Q (fun d => C * f d) := by
  simp only [block,mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun d _ => mul_left_comm _ _ _

lemma block_swap (Q : ℕ) (U : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ U, block Q (f p)) = block Q (fun d => ∑ p ∈ U, f p d) := by
  simp only [block,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

#print axioms div_cost
#print axioms sum_weight
#print axioms block_bound
#print axioms block_swap

end ZwsAudit.Tune
end
