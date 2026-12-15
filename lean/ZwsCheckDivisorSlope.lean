import ZwsCheckDivisorWeight

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Divisor
open AquilaSpline AquilaSpline.Fit AquilaSpline.SourceSpline
open Real ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Hinge ZwsAudit.Moment
open Finset
variable {k m n i j : ℕ} {δ α β ε c C t R a b x y u v : ℝ} {p h f q g : ℝ → ℝ}

def separated (ps : List Panel) : Prop :=
  ∀ z ∈ ps, (0 ≤ z.curve ∧ z.hi ≤ 28) ∨ (z.curve ≤ 0 ∧ 28 ≤ z.lo)

theorem panel_signs : separated panels := by norm_num [separated,panels]

def drop (x y : ℝ) := ramp (wall 28) x - ramp (wall 28) y

lemma scaled_step {z : Panel}
    (hs : (0 ≤ z.curve ∧ z.hi ≤ 28) ∨ (z.curve ≤ 0 ∧ 28 ≤ z.lo))
    (ht : t ∈ Set.Icc (wall z.hi) (wall z.lo)) (h : x ≤ y) :
    coeffP z * (2*drop x y) ≤ coeffP z * (2*ramp t x - 2*ramp t y) := by
  rw [← mul_sub]
  rcases hs with h1|h1
  · have hp : 0 ≤ coeffP z := by
      unfold coeffP eps
      exact div_nonneg (Rat.cast_nonneg.mpr h1.1) (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (compare_ramp h ((wall_flip h1.2).trans ht.1)) (by norm_num)) hp
  have hp : coeffP z ≤ 0 := by
    unfold coeffP eps
    exact div_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr h1.1) (by norm_num)
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left
    (compare_ramp h (ht.2.trans (wall_flip h1.2))) (by norm_num)) hp

lemma piece_drop {z : Panel} (hl : 2 ≤ z.lo) (hm : z.lo ≤ z.hi) (hr : z.hi ≤ 64)
    (hs : (0 ≤ z.curve ∧ z.hi ≤ 28) ∨ (z.curve ≤ 0 ∧ 28 ≤ z.lo))
    (hx : 0 ≤ x) (h : x ≤ y) :
    (↑(z.curve * ((z.hi:ℚ)-z.lo) / 4):ℝ) * drop x y ≤
      coeffP z * (spline (wall z.hi) (wall z.lo) x - spline (wall z.hi) (wall z.lo) y) := by
  have hu : wall z.lo ≤ 1 := (wall_range hl (hm.trans hr)).2.trans (by norm_num)
  have hv := wall_flip hm
  have hh := intervalIntegral.integral_mono_on hv (μ:=volume)
    (f:=fun _ => coeffP z * (2*drop x y))
    (g:=fun t => coeffP z * (2*ramp t x - 2*ramp t y))
    intervalIntegrable_const
    ((continuous_const.mul ((cont_ramp x).sub (cont_ramp y))).intervalIntegrable _ _)
    (fun _ ht => scaled_step hs ht h)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((cont_ramp x).intervalIntegrable _ _)
      ((cont_ramp y).intervalIntegrable _ _),
    spline_area hv hu hx,spline_area hv hu (hx.trans h)] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold wall node coeffP eps
  push_cast
  ring

#print axioms panel_signs
#print axioms piece_drop

end ZwsAudit.Divisor
end
