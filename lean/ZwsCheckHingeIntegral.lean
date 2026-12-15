import ZwsCheckHingeSpline

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace ZwsAudit.Hinge
variable {x y a b z t ξ : ℝ}

theorem cont_ramp (t : ℝ) : Continuous (fun z => 2*ramp z t) := by
  unfold ramp
  fun_prop

theorem ramp_initial (hab : a ≤ b) (hb : b ≤ t) :
    (∫ z : ℝ in a..b, 2*ramp z t) = cap2 b t - cap2 a t := by
  rw [cap_off hb,cap_off (hab.trans hb),sub_zero,← intervalIntegral.integral_zero
    (a:=a) (b:=b) (μ:=volume) (E:=ℝ)]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le hab] at hz
  change 2 * ramp z t = (0:ℝ)
  rw [ramp,max_eq_left (sub_nonpos.mpr (hz.2.trans hb)),mul_zero]

theorem ramp_terminal (hab : a ≤ b) (ha : t ≤ a) :
    (∫ z : ℝ in a..b, 2*ramp z t) = cap2 b t - cap2 a t := by
  rw [cap2,cap2,ramp,ramp,max_eq_right (sub_nonneg.mpr (ha.trans hab)),
    max_eq_right (sub_nonneg.mpr ha)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun z => (z-t)^2) ?_
    ((cont_ramp t).intervalIntegrable a b)
  intro z hz
  rw [Set.uIcc_of_le hab] at hz
  rw [ramp,max_eq_right (sub_nonneg.mpr (ha.trans hz.1))]
  have h := ((hasDerivAt_id' z).sub_const t).pow 2
  convert h using 1
  simp

theorem ramp_area (hab : a ≤ b) (t : ℝ) :
    (∫ z : ℝ in a..b, 2*ramp z t) = cap2 b t - cap2 a t := by
  rcases le_total t a with h|h
  · exact ramp_terminal hab h
  rcases le_total b t with h'|h'
  · exact ramp_initial hab h'
  have hh := (cont_ramp t).intervalIntegrable (μ:=volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh a t) (hh t b),
    ramp_initial h le_rfl,ramp_terminal h' le_rfl]
  ring

theorem spline_area (hab : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) :
    (∫ z : ℝ in a..b, 2*ramp z t) = spline a b t := by
  rw [ramp_area hab,spline_pos_side hab hb ht]

#print axioms spline_area

end ZwsAudit.Hinge
end
