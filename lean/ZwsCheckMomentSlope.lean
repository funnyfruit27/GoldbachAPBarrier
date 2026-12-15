import ZwsCheckMomentRank

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

theorem cont_slope (hp : primitivePair f p h) : Continuous p := by
  have he : p = fun y => (∫ x in (0:ℝ)..y, h x) + p 0 := by
    funext y
    rw [← hp.slope_sub,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.continuous_primitive hp.fieldBound.interval 0).add continuous_const

theorem slope_step (hp : primitivePair f p h) (hR : 0 < R) :
    IntegrableOn (fun a => stepDiff a p 0) (Ioo 0 R) ∧
    (∫ a in Ioo 0 R, stepDiff a p 0) = R*p 0 - (f R-f 0) := by
  have hpc := cont_slope hp
  simp only [stepDiff,zero_add]
  constructor
  · exact (continuous_const.sub hpc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_sub intervalIntegrable_const (hpc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hp.slope a)
      (hpc.intervalIntegrable _ _)]

theorem secant_bound (hp : primitivePair f p h) (hR : 0 < R) :
    |(f R-f 0)/R-p 0| ≤ Real.sqrt R * Real.sqrt (energy R h) := by
  have h1 : ∀ x ∈ Set.uIoc 0 R, ‖p x-p 0‖ ≤ Real.sqrt R * Real.sqrt (energy R h) := by
    rw [Set.uIoc_of_le hR.le]
    exact fun x hx => hp.slope_bound le_rfl hx.1.le hx.2
  have hpc := cont_slope hp
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x => p x - p 0) h1
  rw [intervalIntegral.integral_sub (hpc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hp.slope a)
        (hpc.intervalIntegrable _ _),Real.norm_eq_abs,abs_of_pos hR] at hh
  rw [div_sub' hR.ne',abs_div,abs_of_pos hR,div_le_iff₀ hR]
  exact hh

#print axioms slope_step
#print axioms secant_bound

end ZwsAudit.Moment
end
