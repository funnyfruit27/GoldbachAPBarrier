import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Real Finset
open scoped Classical
namespace ZwsAudit.Rack
set_option exponentiation.threshold 12000
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/- Reciprocal densities on the truncated simplex.
Rescaling the three variables gives u+v+w=2 and a pair sum at most 4/3. -/

def coeff (u v w : ℝ) := u*v + u*w + v*w
def roof (x y : ℝ) :=
  125 * (1/3 - coeff (5*x-1) (5*y-1) (5*(1-x-y)-1) / 13)

lemma on_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u+v+w=2) :
    1 ≤ (1/3 - coeff u v w / 13)*((1+u)*(1+v)*(1+w)) := by
  have h : 0 ≤ coeff u v w := by unfold coeff; positivity
  have h' : 3*coeff u v w ≤ 4 := by
    have t := congrArg (fun x : ℝ => x^2) hs
    unfold coeff
    nlinarith only [t,sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]
  have hp : 0 ≤ 1/3 - coeff u v w / 13 := by linarith
  have hl : 3+coeff u v w ≤ (1+u)*(1+v)*(1+w) := by
    unfold coeff
    linarith only [hs,show 0 ≤ u*v*w by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp)
  nlinarith only [mul_nonneg h (sub_nonneg.mpr h')]

lemma roof_bound {x y : ℝ} (hx : 1/5 ≤ x) (hy : 1/5 ≤ y) (hz : x+y ≤ 4/5) :
    (x*y*(1-x-y))⁻¹ ≤ roof x y := by
  have t : 0 < x*y*(1-x-y) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine (inv_le_iff_one_le_mul₀ t).mpr ?_
  have h := on_three (u:=5*x-1) (v:=5*y-1) (w:=5*(1-x-y)-1)
    (by linarith) (by linarith) (by linarith) (by ring)
  unfold roof
  exact h.trans_eq (by ring)

lemma on_four {u v w t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hs : u+v+w+t=1) :
    2 ≤ (1+u)*(1+v)*(1+w)*(1+t) := by
  have h1 : 1+u+v ≤ (1+u)*(1+v) := by nlinarith
  have h2 : 1+u+v+w ≤ (1+u)*(1+v)*(1+w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1+w))
    nlinarith only [mul_nonneg (add_nonneg hu hv) hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1+t))
  nlinarith only [hs, mul_nonneg (add_nonneg (add_nonneg hu hv) hw) ht]

lemma cell_bound {x y z : ℝ} (hx : 1/5 ≤ x) (hy : 1/5 ≤ y) (hz : 1/5 ≤ z)
    (hs : x+y+z ≤ 4/5) : (x*y*z*(1-x-y-z))⁻¹ ≤ 625/2 := by
  have t : 0 < x*y*z*(1-x-y-z) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  refine (inv_le_iff_one_le_mul₀ t).mpr ?_
  have h := on_four (u:=5*x-1) (v:=5*y-1) (w:=5*z-1) (t:=5*(1-x-y-z)-1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  linarith only [h]

#print axioms on_three
#print axioms roof_bound
#print axioms on_four
#print axioms cell_bound

end ZwsAudit.Rack
end
