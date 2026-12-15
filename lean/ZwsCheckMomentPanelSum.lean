import ZwsCheckMomentPanels
import ZwsCheckMomentMean

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open ZwsAudit.Hinge ZwsAudit.Balance AquilaSpline.Fit AquilaSpline.SourceSpline
variable {b : Panel} {ps : List Panel} {r s : ℤ}

lemma panel (g₀ : Global) (h1 : 2 ≤ b.lo) (h2 : b.lo ≤ b.hi) (h3 : b.hi ≤ 64) :
    HasMain (fun t => coeffP b * spline (wall b.hi) (wall b.lo) t)
      (↑(b.curve * ((b.hi:ℚ)-b.lo) / 4)) := by
  rcases h2.eq_or_lt with h|h
  · simpa only [h,spline,sub_self,mul_zero,zero_div,Rat.cast_zero] using zero_mean
  have h4 : band (wall b.hi) (wall b.lo) := by
    refine ⟨(wall_range (h1.trans h.le) h3).1,?_,(wall_range h1 (h.le.trans h3)).2⟩
    unfold wall eps node
    linarith only [show (b.lo:ℝ) < b.hi by exact_mod_cast h]
  have hh := (mean_spline g₀ h4).mul (coeffP b)
  have he : coeffP b * spanFactor (wall b.hi) (wall b.lo) =
      (↑(b.curve * ((b.hi:ℚ)-b.lo) / 4):ℝ) := by
    unfold coeffP wall spanFactor eps node
    push_cast
    ring
  rw [he] at hh
  exact hh

theorem panels_mean (g₀ : Global) (ha : admissible ps) :
    HasMain (left ps) (area ps) := by
  induction ps with
  | nil => rw [area,Rat.cast_zero];exact zero_mean
  | cons b bs ih =>
    obtain ⟨h1,h2,h3⟩ := ha b (by simp)
    rw [area,Rat.cast_add]
    exact (panel g₀ h1 h2 h3).add (ih (fun z hz => ha z (List.mem_cons_of_mem b hz)))

theorem left_main (g₀ : Global) : HasMain (left panels) 1 := by
  have h := panels_mean g₀ panels_admissible
  rwa [area_panels,Rat.cast_one] at h

#print axioms panel
#print axioms panels_mean
#print axioms left_main

end ZwsAudit.Moment
end
