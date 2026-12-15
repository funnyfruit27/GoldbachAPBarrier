import Mathlib

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace ZwsAudit.Hinge
variable {x y a b z t ξ : ℝ}

def ramp (z t : ℝ) := max 0 (z-t)
def cap2 (z t : ℝ) := ramp z t ^ 2
def tent (z t : ℝ) := cap2 z t - 2 * cap2 (z-1) t + cap2 (z-2) t
def spline (a b t : ℝ) := tent b t - tent a t

theorem cont_cap (z : ℝ) : Continuous (cap2 z) := by
  unfold cap2 ramp
  fun_prop

theorem cont_spline (a b : ℝ) : Continuous (spline a b) := by
  unfold spline tent cap2 ramp
  fun_prop

theorem tent_left (hz : 0 ≤ z) (ht : t ≤ -3) : tent z t = 2 := by
  rw [tent,cap2,cap2,cap2,ramp,ramp,ramp,max_eq_right (by linarith : 0 ≤ z-t),
    max_eq_right (by linarith : 0 ≤ z-1-t),max_eq_right (by linarith : 0 ≤ z-2-t)]
  ring

theorem cap_off (h : z ≤ t) : cap2 z t = 0 := by
  rw [cap2,ramp,max_eq_left (by linarith)]
  norm_num

theorem tent_mid (hz : z ≤ 1) (ht : 0 ≤ t) : tent z t = cap2 z t := by
  rw [tent,cap_off (by linarith : z-1 ≤ t),cap_off (by linarith : z-2 ≤ t)]
  ring

theorem spline_pos_side (ha : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) :
    spline a b t = cap2 b t - cap2 a t := by
  rw [spline,tent_mid hb ht,tent_mid (ha.trans hb) ht]

theorem spline_linear (ha : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) (h : t ≤ a) :
    spline a b t = (b-a)*(a+b-2*t) := by
  rw [spline_pos_side ha hb ht,cap2,cap2,ramp,ramp,max_eq_right (by linarith : 0 ≤ b-t),
    max_eq_right (by linarith : 0 ≤ a-t)]
  ring

theorem spline_off (ha : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) (h : b ≤ t) :
    spline a b t = 0 := by
  rw [spline_pos_side ha hb ht,cap_off h,cap_off (ha.trans h),sub_zero]

theorem supported (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Function.support (spline a b) ⊆ Set.Ioc (-3) 1 := by
  intro t ht
  change spline a b t ≠ 0 at ht
  by_cases h : t ≤ -3
  · exact (ht (by rw [spline,tent_left (ha.trans hab) h,tent_left ha h,sub_self])).elim
  exact ⟨lt_of_not_ge h,le_of_not_gt fun h' =>
    ht (spline_off hab hb (by linarith) (by linarith))⟩

theorem compact (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    HasCompactSupport (spline a b) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((supported ha hab hb).trans Set.Ioc_subset_Icc_self)

#print axioms spline_linear
#print axioms supported
#print axioms compact

end ZwsAudit.Hinge
end
