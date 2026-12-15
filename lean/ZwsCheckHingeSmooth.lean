import ZwsCheckHingeRow

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem mark_ramp_cont (n m : ℕ) :
    Continuous (fun t => 2 * mark n (ramp t) m) := by
  unfold mark ramp
  fun_prop

theorem score_ramp_cont (n a b : ℕ) :
    Continuous (fun t => 2 * score n a b (ramp t)) := by
  unfold score Balance.response mark ramp
  fun_prop

theorem integrate_mark (hl : 0 < Real.log n) (h : x ≤ y) (hy : y ≤ 1) (m : ℕ) :
    (∫ t in x..y, 2 * mark n (ramp t) m) = mark n (spline x y) m := by
  let f (d : ℕ) (t : ℝ) := mob d * (2*ramp t (coordinate n d))
  have eq (t : ℝ) : 2 * mark n (ramp t) m = ∑ d ∈ m.divisors, f d t := by
    rw [mark,mul_sum]
    exact sum_congr rfl fun d _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum
    (show ∀ d ∈ m.divisors, IntervalIntegrable (f d) volume x y from fun d _ =>
      (continuous_const.mul (cont_ramp (coordinate n d))).intervalIntegrable _ _)]
  refine sum_congr rfl fun d hd => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,spline_area h hy
    (coordinate_nonneg hl (Nat.pos_of_mem_divisors hd))]

theorem integrate_score (hl : 0 < Real.log n) (h : x ≤ y) (hy : y ≤ 1) (a b : ℕ) :
    (∫ t in x..y, 2 * score n a b (ramp t)) = score n a b (spline x y) := by
  let f (p : ℕ) (t : ℝ) := logWeight p * (2*mark n (ramp t) (n-p))
  have eq (t : ℝ) : 2 * score n a b (ramp t) =
      Real.log n * ∑ p ∈ samples a b, f p t := by
    rw [score,Balance.response,mul_left_comm,mul_sum (samples a b)]
    congr 1
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (show ∀ p ∈ samples a b, IntervalIntegrable (f p) volume x y from fun p _ =>
      (continuous_const.mul (mark_ramp_cont n (n-p))).intervalIntegrable _ _),score,Balance.response]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,integrate_mark hl h hy]

#print axioms integrate_score

end ZwsAudit.Hinge
end
