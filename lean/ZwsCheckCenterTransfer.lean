import ZwsCheckCenterArea

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem mark_ramp_cont (Z : ℝ) (n m : ℕ) :
    Continuous (fun t => sweep Z t * mark n (ramp t) m) := by
  unfold mark ramp sweep
  fun_prop

theorem score_ramp_cont (Z : ℝ) (n a b : ℕ) :
    Continuous (fun t => sweep Z t * Hinge.score n a b (ramp t)) := by
  unfold Hinge.score Balance.response mark ramp sweep
  fun_prop

theorem integrate_mark (hl : 0 < Real.log n) (hz : 0 ≤ Z) (m : ℕ) :
    (∫ t in (0:ℝ)..Z, sweep Z t * mark n (ramp t) m) = mark n (peak Z) m := by
  let f (d : ℕ) (t : ℝ) := mob d * (sweep Z t*ramp t (coordinate n d))
  have eq (t : ℝ) : sweep Z t * mark n (ramp t) m = ∑ d ∈ m.divisors, f d t := by
    rw [mark,mul_sum]
    exact sum_congr rfl fun d _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum
    (show ∀ d ∈ m.divisors, IntervalIntegrable (f d) volume 0 Z from fun d _ =>
      (show Continuous (f d) by unfold f sweep ramp;fun_prop).intervalIntegrable _ _)]
  refine sum_congr rfl fun d hd => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,area hz
    (coordinate_nonneg hl (Nat.pos_of_mem_divisors hd))]

theorem integrate_score (hl : 0 < Real.log n) (hz : 0 ≤ Z) (a b : ℕ) :
    (∫ t in (0:ℝ)..Z, sweep Z t * Hinge.score n a b (ramp t)) = Hinge.score n a b (peak Z) := by
  let f (p : ℕ) (t : ℝ) := logWeight p * (sweep Z t*mark n (ramp t) (n-p))
  have eq (t : ℝ) : sweep Z t * Hinge.score n a b (ramp t) =
      Real.log n * ∑ p ∈ samples a b, f p t := by
    rw [Hinge.score,Balance.response,mul_left_comm,mul_sum (samples a b)]
    congr 1
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (show ∀ p ∈ samples a b, IntervalIntegrable (f p) volume 0 Z from fun p _ =>
      (continuous_const.mul (mark_ramp_cont Z n (n-p))).intervalIntegrable _ _),Hinge.score,Balance.response]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,integrate_mark hl hz]


#print axioms integrate_score

end ZwsAudit.Center
end
