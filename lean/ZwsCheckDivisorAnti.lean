import ZwsCheckDivisorSlope

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Divisor
open AquilaSpline AquilaSpline.Fit AquilaSpline.SourceSpline
open Real ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Hinge ZwsAudit.Moment
open Finset
variable {k m n i j : ℕ} {δ α β ε c C t R a b x y u v : ℝ} {p h f q g : ℝ → ℝ}

lemma left_drop {ps : List Panel} (hs : separated ps) (ha : admissible ps)
    (hx : 0 ≤ x) (h : x ≤ y) :
    (↑(area ps):ℝ) * drop x y ≤ left ps x - left ps y := by
  induction ps with
  | nil => simp [left,area]
  | cons b bs ih =>
    obtain ⟨h1,h2,h3⟩ := ha b (by simp)
    have h4 := piece_drop h1 h2 h3 (hs b (by simp)) hx h
    have h5 := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      (fun z hz => ha z (List.mem_cons_of_mem _ hz))
    rw [area,Rat.cast_add,add_mul,left,left,add_sub_add_comm,← mul_sub]
    exact add_le_add h4 h5

theorem decreasing (hx : 0 ≤ x) (h : x ≤ y) : wt y ≤ wt x := by
  have h1 := left_drop panel_signs panels_admissible hx h
  rw [area_panels,Rat.cast_one,one_mul] at h1
  exact sub_nonneg.mp (le_trans (sub_nonneg.mpr
    (max_le_max le_rfl (sub_le_sub_left h _))) h1)

theorem nonnegative (hx : 0 ≤ x) : 0 ≤ wt x := by
  rcases le_total x level with h|h
  · simpa only [support_bound (le_refl level)] using decreasing hx h
  exact (support_bound h).ge

theorem bounded (hx : 0 ≤ x) : wt x ≤ 1/2 :=
  (decreasing le_rfl hx).trans_eq initial

#print axioms left_drop
#print axioms decreasing
#print axioms nonnegative
#print axioms bounded

end ZwsAudit.Divisor
end
