import ZwsCheckPrimeMarkTraceWeight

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

lemma trace_row (q : ℕ) :
    (∑ d ∈ q.divisors, |Tune.weight q d|) ≤
      ∑ d ∈ q.divisors, Zero.coeff d * ((q/d:ℕ) * Zero.coeff (q/d)) := by
  rw [← Nat.sum_div_divisors q (fun d => |Tune.weight q d|)]
  refine sum_le_sum fun d hd => ?_
  have he := Marked.coeff_sub d (q/d)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at he
  rw [Tune.weight,abs_mul,abs_of_nonneg (Zero.coeff_nonneg _),abs_mul,Nat.abs_cast]
  refine (mul_le_mul he
    (mul_le_of_le_one_left (Nat.cast_nonneg (q/d)) (Zero.mob_le _)) (by positivity)
    (mul_nonneg (Zero.coeff_nonneg _) (Zero.coeff_nonneg _))).trans_eq ?_
  ring

/-- No logarithmic factor in the cost of the whole truncated block. -/
theorem trace_cost (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, |Tune.weight q d|) ≤ 16*Q := by
  apply le_trans (sum_le_sum (s:=Icc 1 Q) fun q _ => trace_row q)
  rw [trace_swap Q (fun d e => Zero.coeff d * ((e:ℝ)*Zero.coeff e))]
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, (Zero.coeff d/d)*(4*Q) := by
      refine sum_le_sum fun d _ => ?_
      rw [←mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (trace_mean _) (Zero.coeff_nonneg d))
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num : (0:ℝ)≤4))
        (Zero.coeff_nonneg d)).trans_eq
      ring
    _ ≤ _ := by
      rw [←sum_mul]
      apply (mul_le_mul_of_nonneg_right (trace_inv_phi Q) (by positivity : (0:ℝ) ≤ 4*Q)).trans_eq
      ring

lemma trace_bound {f : ℕ → ℝ} (hc : 0 ≤ C) (h : ∀ d ∈ Icc 1 Q, |f d| ≤ C) :
    |block Q f| ≤ 16*Q*C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (trace_cost Q) hc)
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h d (Zero.div_range hq hd)) (abs_nonneg _)

#print axioms trace_row
#print axioms trace_cost
#print axioms trace_bound

end ZwsAudit.PrimeMark
end
