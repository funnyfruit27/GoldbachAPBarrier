import ZwsCheckMomentSlope
import ZwsCheckMomentMeas

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

/-- Only the part hurting a lower bound, in units of the full simplex law. -/
def loss (R : ℝ) (f : ℝ → ℝ) (k : ℕ) := (part (fun y => -y) k R f).toReal

/-- Twice the loss minus the absolute moment is the negative of the signed
    first moment. -/
def bias (R : ℝ) (f : ℝ → ℝ) (k : ℕ) := 2 * loss R f k - (absMass k R f).toReal

theorem bias_zero (hR : 0 < R) (f : ℝ → ℝ) : bias R f 0 = (f R-f 0)/R := by
  rw [bias,loss,part_zero hR,absMass_zero hR,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/R),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ |f 0 - f R|/R)]
  rcases le_total (f 0) (f R) with h|h
  · rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ -(f 0-f R)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [ENNReal.ofReal_of_nonpos (by linarith : -(f 0-f R) ≤ 0),
      ENNReal.toReal_zero,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem bias_step (hp : primitivePair f p h) (hR : 0 < R) (k : ℕ) :
    IntegrableOn (fun a => bias (R-a) (stepDiff a f) k) (Ioo 0 R) ∧
    R * bias R f (k+1) = ∫ a in Ioo 0 R, bias (R-a) (stepDiff a f) k := by
  obtain ⟨h1,h2⟩ := real_step (q:=fun y => -y) measurable_id.neg
    (fun y => neg_le_abs y) hp hR k
  obtain ⟨h3,h4⟩ := real_step (q:=fun y => |y|) measurable_id.abs
    (fun _ => le_rfl) hp hR k
  have hi := h1.const_mul (2:ℝ)
  refine ⟨hi.sub h3,?_⟩
  unfold bias loss
  have ha : absMass = part (fun y => |y|) := rfl
  rw [ha,integral_sub hi h3,integral_const_mul,← h2,← h4]
  ring

def deviation (R : ℝ) (f p : ℝ → ℝ) (k : ℕ) :=
  (∑ j ∈ Finset.range (k+1), bias R f j) - p 0

theorem deviation_step (hp : primitivePair f p h) (hR : 0 < R) (k : ℕ) :
    R * deviation R f p (k+1) =
      ∫ a in Ioo 0 R, deviation (R-a) (stepDiff a f) (stepDiff a p) k := by
  have hi : ∀ j ∈ Finset.range (k+1), Integrable (fun a => bias (R-a) (stepDiff a f) j)
      (volume.restrict (Ioo 0 R)) := fun j _ => (bias_step hp hR j).1
  unfold deviation
  rw [integral_sub (integrable_finsetSum _ hi) (slope_step hp hR).1,integral_finsetSum _ hi,
    (slope_step hp hR).2,Finset.sum_range_succ',bias_zero hR]
  have he : (∑ j ∈ Finset.range (k+1), ∫ a in Ioo 0 R, bias (R-a) (stepDiff a f) j) =
      R * ∑ j ∈ Finset.range (k+1), bias R f (j+1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (bias_step hp hR j).2.symm
  rw [he]
  field_simp
  ring

#print axioms bias_step
#print axioms deviation_step

end ZwsAudit.Moment
end
