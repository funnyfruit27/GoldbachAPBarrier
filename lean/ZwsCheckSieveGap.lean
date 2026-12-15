import ZwsCheckSieveBracket

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {P : Finset ℕ} {b : ℕ → Fin h} {a t' : ℕ → ℝ}

theorem block_gap (m : ℕ) (hh : 0 < h) (hx : 0 ≤ x)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ 1/2)
    (ht : ∀ i ∈ P, 0 ≤ t' i ∧ t' i ≤ x / (2:ℝ)^(b i).val)
    (hs : ∀ j, ∑ i ∈ box P b j, a i ≤ 8) :
    alt (bot P b m) a ≤ density a P ∧ density a P ≤ alt (top P b m) a ∧
    alt (top P b m) a - alt (bot P b m) a ≤ budget m * alt (top P b m) a := by
  let u := fun j => trunc a (box P b j) (cut m j)
  let e := fun j => layer a (box P b j) (cut m j+1)
  have hb := brackets (P := P) (b := b) (a := a) (t' := t') m hh hx
    (fun i hi => ⟨(ha i hi).1, (ha i hi).2.trans (by norm_num), ht i hi⟩)
  have hu (j) : density a (box P b j) ≤ u j := sub_nonneg.mp (hb.1 j).1
  have hbox (j) (i) (hi : i ∈ box P b j) := ha i (mem_filter.mp hi).1
  have hp (j) : 0 ≤ u j :=
    (Real.exp_pos _).le.trans ((density_guard (hbox j) (hs j)).trans (hu j))
  refine ⟨hb.2.1, hb.2.2.1, ?_⟩
  rw [hb.2.2.2.2.1, hb.2.2.2.1]
  calc
    _ ≤ ∑ j : Fin h, (Real.exp 32 / 2^(2*(m+j.val)+1)) * (∏ l, u l) := by
      refine sum_le_sum fun j _ => ?_
      have he : e j ≤ Real.exp 32 / 2^(2*(m+j.val)+1) * u j :=
        layer_relative (hbox j) (hs j) (hu j) _
      rw [← mul_prod_erase univ u (mem_univ j), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (prod_nonneg fun l _ => hp l)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (block_factor m h) (prod_nonneg fun l _ => hp l)

theorem bracket_error (m : ℕ) (hh : 0 < h) (hx : 0 ≤ x)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ 1/2)
    (ht : ∀ i ∈ P, 0 ≤ t' i ∧ t' i ≤ x / (2:ℝ)^(b i).val)
    (hs : ∀ j, ∑ i ∈ box P b j, a i ≤ 8)
    (hm : budget m ≤ 1/2) :
    (1-2*budget m) * density a P ≤ alt (bot P b m) a ∧
    alt (top P b m) a ≤ (1+2*budget m) * density a P := by
  obtain ⟨hl, hu, hgap⟩ := block_gap m hh hx ha ht hs
  have h0 : 0 ≤ density a P := prod_nonneg fun i hi =>
    sub_nonneg.mpr ((ha i hi).2.trans (by norm_num))
  have hb : 0 ≤ budget m := by unfold budget; positivity
  have ht' : alt (top P b m) a ≤ 2 * density a P := by
    nlinarith [mul_le_mul_of_nonneg_right hm (h0.trans hu)]
  have := mul_le_mul_of_nonneg_left ht' hb
  constructor <;> linarith

theorem budget_tends : Tendsto budget atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_atTop_mono (f := fun m : ℕ => m) (g := fun m => 2*m)
      (fun m => by omega) tendsto_id)

#print axioms block_gap
#print axioms bracket_error
#print axioms budget_tends

end ZwsAudit.Sieve
end
