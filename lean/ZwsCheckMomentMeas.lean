import ZwsCheckMomentRank

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

/- Joint measurability is needed before passing to real integrals. -/
theorem meas_part (k : ℕ) (R : ℝ) (hm : Measurable f) (hq : Measurable q) :
    Measurable (fun a => part q k (R-a) (stepDiff a f)) := by
  let S : Set (ℝ × (Fin k → ℝ)) := {z | z.2 ∈ simplex k (R-z.1)}
  let Y (z : ℝ × (Fin k → ℝ)) := coord (R-z.1) z.2
  have hs : MeasurableSet S := by
    have he : S = (⋂ i : Fin k, {z : ℝ × (Fin k → ℝ) | 0 < z.2 i}) ∩
        {z | (∑ i, z.2 i) < R-z.1} := by
      ext z
      simp [S,simplex]
    rw [he]
    have hi (i : Fin k) : Measurable (fun z : ℝ × (Fin k → ℝ) => z.2 i) := by fun_prop
    have ht : Measurable (fun z : ℝ × (Fin k → ℝ) => ∑ i, z.2 i) := by fun_prop
    have hr : Measurable (fun z : ℝ × (Fin k → ℝ) => R-z.1) := by fun_prop
    exact (MeasurableSet.iInter fun i => measurableSet_lt (measurable_const (a:=(0:ℝ)))
      (hi i)).inter (measurableSet_lt ht hr)
  have hy : Measurable Y := by
    apply Measurable.of_eval
    intro i
    induction i using Fin.lastCases with
    | last => simp only [Y,coord,Fin.snoc_last];fun_prop
    | cast i => simp only [Y,coord,Fin.snoc_castSucc];fun_prop
  let T (z : ℝ × (Fin k → ℝ)) :=
    divided (fun y => ENNReal.ofReal (q (diff (stepDiff z.1 f) y))) (Y z)
  have ht : Measurable T := by
    unfold T divided diff stepDiff
    fun_prop
  have he (a : ℝ) : part q k (R-a) (stepDiff a f) =
      ∫⁻ u : Fin k → ℝ, S.indicator T (a,u) := by
    rw [part,rankMass,slice,← lintegral_indicator (simplex_measurable _ _)]
    rfl
  simp_rw [he]
  exact (ht.indicator hs).lintegral_prod_right'

theorem real_step (hq : Measurable q) (hq' : ∀ y, q y ≤ |y|)
    (hp : primitivePair f p h) (hR : 0 < R) (k : ℕ) :
    IntegrableOn (fun a => (part q k (R-a) (stepDiff a f)).toReal) (Ioo 0 R) ∧
    R * (part q (k+1) R f).toReal =
      ∫ a in Ioo 0 R, (part q k (R-a) (stepDiff a f)).toReal := by
  have hm := (meas_part k R hp.continuous.measurable hq).aemeasurable
    (μ:=volume.restrict (Ioo 0 R))
  have he := part_step k R hp.continuous.measurable hq
  constructor
  · apply integrable_toReal_of_lintegral_ne_top hm
    rw [← he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_part hq' hp hR _).ne
  rw [integral_toReal hm, ← he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hR.le]
  exact ae_restrict_of_forall_mem measurableSet_Ioo
    (fun a ha => finite_part hq' (hp.step a) (sub_pos.mpr ha.2) _)

#print axioms meas_part
#print axioms real_step

end ZwsAudit.Moment
end
