import ZwsCheckMirrorDual

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Adapted from GoldbachBinaryMajorArcs, AnalyticNumberTheory by lixiang90,
via Goldbach-Proofs 49ca6da4d784375fd8d1b5425b01e4de4047b2f2.
Now applied to two reflected, complex-weighted profiles.
-/

private theorem envelope (u : 0 < H) (v : H ≤ 1/2) :
    IntervalIntegrable (fun x : ℝ => 1/(4*x^2)) volume H (1/2) ∧
    (∫ x in H..(1/2), 1/(4*x^2)) ≤ 1/(4*H) := by
  have hz : (0 : ℝ) ∉ Set.uIcc H (1 / 2) := by
    rw [Set.uIcc_of_le v]
    exact fun h => u.not_ge h.1
  have hc : ContinuousOn (fun x : ℝ => 1 / (4 * x ^ 2)) (Set.uIcc H (1 / 2)) := by
    apply continuousOn_const.div (continuous_const.mul (continuous_id.pow 2)).continuousOn
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hz hx
    change (4 : ℝ) * x ^ 2 ≠ 0
    exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hx0)
  refine ⟨hc.intervalIntegrable,?_⟩
  have he (x : ℝ) : 1 / (4 * x ^ 2) = (1 / 4) * x ^ (-2 : ℤ) := by
    simp [zpow_neg, div_mul_eq_div_mul_one_div, one_div, mul_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
  norm_num
  field_simp [u.ne']
  nlinarith [sq_nonneg H]

theorem part_tail (h : f n = 0) (u : 0 < H) (v : H ≤ 1/2) :
    power n f - part n f H ≤ variation n f ^ 2 / (2 * H) := by
  let W := fun x : ℝ => ‖wave n f x‖^2
  have a : Continuous W := (continuous_wave n f).norm.pow 2
  have bound (φ : ℝ → ℝ) (z : Continuous φ) (hp : ∀ x ≥ H, |φ x|=x) :
      (∫ x in H..(1/2), W (φ x)) ≤ variation n f ^ 2 * (1/(4*H)) := by
    obtain ⟨ci,w⟩ := envelope u v
    have d := mul_le_mul_of_nonneg_left w (sq_nonneg (variation n f))
    rw [← intervalIntegral.integral_const_mul] at d
    refine le_trans ?_ d
    refine intervalIntegral.integral_mono_on v ((a.comp z).intervalIntegrable _ _)
      (ci.const_mul _) ?_
    intro x hx
    have t := hp x hx.1
    have b := wave_tail (x:=φ x) h (t.symm ▸ (u.trans_le hx.1)) (t.symm ▸ hx.2)
    rw [t] at b
    exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by ring)
  have e := bound (fun x => x) continuous_id (fun _ hx => abs_of_pos (u.trans_le hx))
  have g := bound (fun x => -x) continuous_neg
    (fun _ hx => by rw [abs_neg,abs_of_pos (u.trans_le hx)])
  rw [intervalIntegral.integral_comp_neg] at g
  have h₁ := intervalIntegral.integral_add_adjacent_intervals («μ»:=volume)
    (a.intervalIntegrable (-(1/2)) (-H)) (a.intervalIntegrable (-H) H)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals («μ»:=volume)
    (a.intervalIntegrable (-(1/2)) H) (a.intervalIntegrable H (1/2))
  rw [←part_half]
  change (∫ x in (-(1/2))..(1/2), W x) - (∫ x in (-H)..H, W x) ≤ _
  rw [←h₂,←h₁]
  calc
    _ = (∫ x in (-(1/2))..(-H), W x) + (∫ x in H..(1/2), W x) := by ring
    _ ≤ _ := (add_le_add g e).trans_eq (by ring)

#print axioms part_tail

end ZwsAudit.Mirror
end
