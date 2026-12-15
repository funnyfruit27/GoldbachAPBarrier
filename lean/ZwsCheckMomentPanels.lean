import ZwsCheckMomentTrack
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileGram

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open ZwsAudit.Hinge AquilaSpline.Fit AquilaSpline.SourceSpline
variable {b : Panel} {ps : List Panel} {r s : ℤ}

def wall (j : ℤ) := 1/2 - eps * node j

def coeffP (b : Panel) := (b.curve:ℝ) / (2*eps)

def left : List Panel → ℝ → ℝ
  | [], _ => 0
  | b :: bs, t => coeffP b * spline (wall b.hi) (wall b.lo) t + left bs t

lemma wall_range (hr : 2 ≤ r) (hs : r ≤ 64) :
    1/100 ≤ wall r ∧ wall r ≤ 4999/10000 := by
  have h1 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (r:ℝ) ≤ 64 := by exact_mod_cast hs
  unfold wall eps node
  constructor <;> linarith

lemma wall_flip (hr : r ≤ s) : wall s ≤ wall r := by
  unfold wall eps node
  linarith only [show (r:ℝ) ≤ s by exact_mod_cast hr]

theorem left_cont (ps : List Panel) : Continuous (left ps) := by
  induction ps with
  | nil => exact continuous_const
  | cons b bs ih => exact (continuous_const.mul (cont_spline _ _)).add ih

theorem switch (j : ℤ) (t : ℝ) :
    cap2 (wall j) (1-t) - cap2 (wall j) t =
      eps^2 * bend j ((t-1/2)/eps) := by
  have he : 0 < eps := by norm_num [eps]
  have h1 : wall j - (1-t) = eps * ((t-1/2)/eps-node j) := by
    unfold wall
    field_simp
    ring
  have h2 : wall j-t = eps * (-((t-1/2)/eps)-node j) := by
    unfold wall
    field_simp
    ring
  unfold cap2 ramp bend squareHinge
  have heq (y : ℝ) : max 0 (eps*y) = eps * max y 0 := by
    rw [mul_max_of_nonneg _ _ he.le,mul_zero,max_comm]
  rw [h1,h2,heq,heq,mul_pow,mul_pow,← mul_sub]

theorem restore (hc : admissible ps) (ht : t ∈ Icc (0:ℝ) 1) :
    left ps t - left ps (1-t) = -eps * ordinate ps ((t-1/2)/eps) := by
  induction ps with
  | nil => simp [left,ordinate]
  | cons b bs ih =>
    obtain ⟨hl,hc',hh⟩ := hc b (by simp)
    have h2 := (wall_range hl (hc'.trans hh)).2
    have hu : wall b.lo ≤ 1 := by linarith
    have ih' := ih (fun z hz => hc z (List.mem_cons_of_mem b hz))
    rw [left,left,ordinate,spline_pos_side (wall_flip hc') hu ht.1,
      spline_pos_side (wall_flip hc') hu (sub_nonneg.mpr ht.2),coeffP]
    have h3 := switch b.lo t
    have h4 := switch b.hi t
    unfold eps at *
    linear_combination ih' - 2500*(b.curve:ℝ)*h3 + 2500*(b.curve:ℝ)*h4

theorem panels_identity (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    1/2-t = left panels t-left panels (1-t)+profile t := by
  rw [restore panels_admissible ht,profile,B]
  unfold eps
  ring

theorem flat_origin (hp : primitivePair profile p h) : p 0 = 0 := by
  have he : profile =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)] with x hx
    by_contra hn
    exact hx.not_ge (profile_support hn).1
  exact (hp.slope 0).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)

#print axioms left_cont
#print axioms restore
#print axioms panels_identity
#print axioms flat_origin

end ZwsAudit.Moment
end
