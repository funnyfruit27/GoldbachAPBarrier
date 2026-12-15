import ZwsCheckMomentLinear

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open ZwsAudit.Hinge ZwsAudit.Balance AquilaSpline.Fit AquilaSpline.SourceSpline
variable {b : Panel} {ps : List Panel} {r s : ℤ}

lemma tail_panel (h1 : 2 ≤ b.lo) (h2 : b.lo ≤ b.hi) (h3 : b.hi ≤ 64) :
    HasTail (fun t => coeffP b * spline (wall b.hi) (wall b.lo) t) := by
  rcases h2.eq_or_lt with h|h
  · simpa only [h,spline,sub_self,mul_zero] using zero_tail
  have h4 : band (wall b.hi) (wall b.lo) := by
    refine ⟨(wall_range (h1.trans h.le) h3).1,?_,(wall_range h1 (h.le.trans h3)).2⟩
    unfold wall eps node
    linarith only [show (b.lo:ℝ) < b.hi by exact_mod_cast h]
  exact (alt_spline h4).mul (coeffP b)

theorem panels_tail (ha : admissible ps) : HasTail (left ps) := by
  induction ps with
  | nil => exact zero_tail
  | cons b bs ih =>
    obtain ⟨h1,h2,h3⟩ := ha b (by simp)
    exact (tail_panel h1 h2 h3).add (ih (fun z hz => ha z (List.mem_cons_of_mem b hz)))

theorem left_tail : HasTail (left panels) := panels_tail panels_admissible

#print axioms tail_panel
#print axioms panels_tail
#print axioms left_tail

end ZwsAudit.Moment
end
