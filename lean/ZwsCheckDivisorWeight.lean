import ZwsCheckMomentFull

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Divisor
open AquilaSpline AquilaSpline.Fit AquilaSpline.SourceSpline
open Real ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Hinge ZwsAudit.Moment
open Finset
variable {k m n i j : ℕ} {δ α β ε c C t R a b x y u v : ℝ} {p h f q g : ℝ → ℝ}

def level : ℝ := 4999/10000
def wt := left panels

lemma left_zero {ps : List Panel} (ha : admissible ps) (hx : level ≤ x) :
    left ps x = 0 := by
  induction ps with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨l,m,r⟩ := ha b (by simp)
    have hu := (wall_range l (m.trans r)).2
    rw [left,ih (fun z hz => ha z (List.mem_cons_of_mem b hz)),
      spline_off (wall_flip m) (hu.trans (by norm_num))
        ((show 0 ≤ level by norm_num [level]).trans hx) (hu.trans hx),mul_zero,add_zero]

theorem support_bound (hx : level ≤ x) : wt x = 0 := left_zero panels_admissible hx

theorem initial : wt 0 = 1/2 := by
  have h := panels_identity 0 ⟨le_rfl,zero_le_one⟩
  have h1 : Fit.profile 0 = 0 := by
    by_contra hn
    have := profile_support (show (0:ℝ) ∈ Function.support Fit.profile from hn)
    norm_num at this
  rw [sub_zero,sub_zero,h1,left_zero panels_admissible (show level ≤ 1 by norm_num [level])] at h
  unfold wt
  linarith

lemma compare_ramp (h : x ≤ y) (h1 : a ≤ b) :
    ramp a x - ramp a y ≤ ramp b x - ramp b y := by
  unfold ramp
  rcases le_total b y with h2|h2
  · rw [max_eq_left (by linarith : a-y ≤ 0),max_eq_left (by linarith : b-y ≤ 0)]
    rw [sub_zero,sub_zero]
    exact max_le_max le_rfl (by linarith)
  rw [max_eq_right (by linarith : 0 ≤ b-x),max_eq_right (by linarith : 0 ≤ b-y)]
  rcases le_total a x with h3|h3
  · rw [max_eq_left (by linarith : a-x ≤ 0),max_eq_left (by linarith : a-y ≤ 0)]
    linarith
  rw [max_eq_right (by linarith : 0 ≤ a-x)]
  linarith only [le_max_right (0:ℝ) (a-y)]

#print axioms support_bound
#print axioms initial
#print axioms compare_ramp

end ZwsAudit.Divisor
end
