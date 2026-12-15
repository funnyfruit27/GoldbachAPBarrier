import ZwsCheckMirrorKernel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem series_bound (h : f n = 0) (a : 1 ≤ n) (ev : Even n) (l : 1 ≤ Real.log n)
    (hR : 2 ≤ R) (r : R ≤ M) (hn : 2*(M:ℝ)^2 ≤ n)
    (u : variation n f ^2 * n * R ≤ power n f * M) :
    |partialModel n M f - singularSeries n * power n f| ≤
      (power n f/Real.log R)*ceilingCost n := by
  let b := fun q : ℕ => singularTermBinary q n
  let s := fun q : ℕ => b q * slice n M f q
  have z (q : ℕ) (hq : q ∉ Icc 1 M) : s q = 0 := by simp only [s,slice,ite_eq_right hq,mul_zero]
  have hv : Summable s := summable_of_ne_finset_zero z
  have hv' : ∑' q, s q = partialModel n M f := by
    rw [tsum_eq_sum z]
    exact sum_congr rfl fun q hq => by simp only [s,b,slice,ite_eq_left hq]
  have hw : Summable (fun q => b q * power n f) :=
    (summable_singularTermBinary a).mul_right _
  have hw' : ∑' q, b q * power n f = singularSeries n * power n f := by
    rw [tsum_mul_right,←same_series a ev]
    rfl
  have he := moment a ev l
  have hb := he.1.mul_left (power n f/Real.log R)
  have pt (q : ℕ) : ‖s q - b q * power n f‖ ≤ power n f / Real.log R * cost n q := by
    by_cases hq : q=0
    · subst q;simp [s,b,cost,ram]
    unfold s
    rw [←mul_sub,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (truncated_error h hR r hn u (Nat.pos_of_ne_zero hq))
      (abs_nonneg _)).trans_eq ?_
    unfold b cost ram
    ring
  rw [←hv',←hw',←hv.tsum_sub hw,←Real.norm_eq_abs]
  have hp := power_nn n f
  have hr := Real.log_pos (show 1 < (R:ℝ) by exact_mod_cast hR)
  calc
    _ ≤ ∑' q, ‖s q - b q * power n f‖ := norm_tsum_le_tsum_norm (hv.sub hw).norm
    _ ≤ _ := ((hv.sub hw).norm.tsum_le_tsum pt hb).trans (by
      rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left he.2 (by positivity))

#print axioms series_bound

end ZwsAudit.Mirror
end
