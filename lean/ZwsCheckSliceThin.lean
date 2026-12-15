import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.FactorSimplexCount

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

/- The upper part of the last-prime interval can be cut at any fixed fraction.
   This is a variant of PrimeSimplex.dyadicLimit and whole_card. -/
def topPart (α y : ℝ) := (whole y).filter (fun q : ℕ => α*y < (q:ℝ))

lemma topCard (ha : 1/2 ≤ α) (hb : α ≤ 1) (ht : 0 ≤ t) :
    ((topPart α t).card:ℝ) = piCount t - piCount (α*t) := by
  have h : topPart α t = ⌊t⌋₊.primesLE \ ⌊α*t⌋₊.primesLE := by
    have h0 : 0 ≤ α*t := mul_nonneg (by linarith) ht
    ext q
    rw [topPart, mem_filter,whole,Finset.mem_sdiff,Finset.mem_sdiff,Nat.mem_primesLE,
      Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff h0,
      Nat.le_floor_iff (show 0 ≤ t/2 by linarith)]
    constructor
    · exact fun h => ⟨h.1.1,fun hh => h.2.not_ge hh.1⟩
    rintro ⟨h1,h2⟩
    have hq := lt_of_not_ge (show ¬ (q:ℝ) ≤ α*t from fun h => h2 ⟨h,h1.2⟩)
    exact ⟨⟨h1,fun h => hq.not_ge (h.1.trans (by nlinarith))⟩,hq⟩
  have he := Nat.primesLE_mono (Nat.floor_le_floor (show α*t ≤ t by nlinarith))
  rw [h,card_sdiff_of_subset he,Nat.cast_sub (card_le_card he)]
  simp only [Nat.primesLE_card_eq_primeCounting,piCount]

lemma logProd (ha : 0 < α) :
    Tendsto (fun t => log (α*t) / log t) atTop (𝓝 1) := by
  have h := (logConst (log α)).add (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [log_mul ha.ne' (by linarith),add_div,div_self (log_pos ht).ne']

theorem partLimit (ha : 1/2 ≤ α) (hb : α ≤ 1) :
    Tendsto (fun t => ((topPart α t).card:ℝ) * 2 * log t / t) atTop (𝓝 (2*(1-α))) := by
  have ha' : 0 < α := by linarith
  have h := (piLimit.mul_const 2).sub
    (((piLimit.comp (tendsto_id.const_mul_atTop ha')).div (logProd ha') one_ne_zero).mul_const (2*α))
  rw [show (1:ℝ)*2-1/1*(2*α)=2*(1-α) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop ha').eventually (eventually_gt_atTop 1)] with t ht ht'
  change 1 < α*t at ht'
  have hl := log_pos ht'
  have ht0 : 0<t := by linarith
  rw [topCard ha hb ht0.le]
  simp only [Pi.div_apply,Function.comp_apply,id_eq]
  have hl0 := log_pos ht
  have h1 : 0 < log (t*α) := mul_comm α t ▸ hl
  field_simp [hl.ne',hl0.ne',h1.ne']

theorem fractionLimit (ha : 1/2 ≤ α) (hb : α ≤ 1) :
    Tendsto (fun t => ((topPart α t).card:ℝ) / (whole t).card) atTop (𝓝 (2*(1-α))) := by
  have h := (partLimit ha hb).div dyadicLimit one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hl := log_pos ht
  have ht0 : 0<t := by linarith
  rw [Pi.div_apply,dyadic,← whole_card ht0.le]
  field_simp

#print axioms fractionLimit

end ZwsAudit.Slice
end
