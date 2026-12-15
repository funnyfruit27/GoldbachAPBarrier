import ZwsCheckMomentStep

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

/- Signed counterpart of AquilaSpline.absMass_decay. The inhomogeneous
   rank-one term cancels the integral of the translated starting slope. -/
theorem deviation_bound (hp : primitivePair f p h) (hR : 0 < R) (k : ℕ) :
    |deviation R f p k| ≤ shrink^k * (Real.sqrt R * Real.sqrt (energy R h)) := by
  induction k generalizing f p h R with
  | zero =>
    rw [deviation,Finset.sum_range_one,bias_zero hR,pow_zero,one_mul]
    exact secant_bound hp hR
  | succ k ih =>
    let B := R * (shrink^(k+1) * (Real.sqrt R * Real.sqrt (energy R h)))
    let E := fun a => deviation (R-a) (stepDiff a f) (stepDiff a p) k
    have hs := shrink_nonneg
    have hb : 0 ≤ B := by unfold B;positivity
    have hL : (∫⁻ a in Ioo 0 R, ENNReal.ofReal ‖E a‖) ≤ ENNReal.ofReal B := by
      calc
        _ ≤ ∫⁻ a in Ioo 0 R, ENNReal.ofReal (shrink^k) *
            ENNReal.ofReal (Real.sqrt (R-a) * Real.sqrt (energy (R-a) (stepDiff a h))) := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro a ha
          rw [← ENNReal.ofReal_mul (pow_nonneg hs k),Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (ih (hp.step a) (sub_pos.mpr ha.2))
        _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (mul_le_mul_right (averaged_roots hp.fieldBound hR) _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (pow_nonneg hs k)]
          congr 1
          unfold B shrink
          ring
    apply (mul_le_mul_iff_right₀ hR).mp
    rw [show R * |deviation R f p (k+1)| = |R * deviation R f p (k+1)|
      from by rw [abs_mul,abs_of_pos hR],deviation_step hp hR k]
    exact (norm_integral_le_lintegral_norm E).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hb))

#print axioms deviation_bound

end ZwsAudit.Moment
end
