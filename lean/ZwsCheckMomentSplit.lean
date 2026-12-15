import ZwsCheckMomentDecay

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

theorem limit_bias (hp : primitivePair f p h) (hR : 0 < R) :
    Tendsto (fun k => ∑ j ∈ Finset.range (k+1), bias R f j) atTop (𝓝 (p 0)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one shrink_nonneg shrink_lt_one).mul_const
    (Real.sqrt R * Real.sqrt (energy R h))
  rw [zero_mul] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with k hk
  rw [Real.dist_eq]
  exact (deviation_bound hp hR k).trans_lt hk

theorem summable_loss (hp : primitivePair f p h) (hR : 0 < R) :
    Summable (loss R f) := by
  refine (summable_variation hp hR).of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) ?_
  intro k
  rw [variation_eq_mass k R hp.continuous.measurable]
  exact ENNReal.toReal_mono (finite_abs hp hR k).ne (part_le (fun y => neg_le_abs y) k R f)

/-- The first moment is controlled by the slope at the origin, with no
    endpoint or symmetry hypothesis. -/
theorem split_loss (hp : primitivePair f p h) (hR : 0 < R) :
    2*(∑' k, loss R f k) = (∑' k, variation R f k) + p 0 := by
  have hl := ((summable_loss hp hR).hasSum.mul_left (2:ℝ)).sub
    (summable_variation hp hR).hasSum
  have hz := hl.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun k => ∑ j ∈ Finset.range (k+1), bias R f j)
      atTop (𝓝 (2*(∑' k, loss R f k) - ∑' k, variation R f k)) := by
    apply hz.congr
    intro k
    apply Finset.sum_congr rfl
    intro j _
    simp only [bias,variation_eq_mass _ _ hp.continuous.measurable]
  linarith only [tendsto_nhds_unique ht (limit_bias hp hR)]

theorem partial_loss (hp : primitivePair f p h) (hR : 0 < R) (S : Finset ℕ) :
    2 * (∑ k ∈ S, loss R f k) ≤ (∑' k, variation R f k) + p 0 := by
  rw [← split_loss hp hR]
  exact mul_le_mul_of_nonneg_left
    ((summable_loss hp hR).sum_le_tsum S (fun _ _ => ENNReal.toReal_nonneg)) (by norm_num)

#print axioms limit_bias
#print axioms split_loss
#print axioms partial_loss

end ZwsAudit.Moment
end
