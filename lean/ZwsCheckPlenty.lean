import ZwsCheckLabels
import ZwsCheckRegion

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! Bound the multiplicity of an individual modulus. -/

theorem ceiling :
    ∀ᶠ x : ℝ in atTop, (box x).card * Real.log x ≤ 3*x := by
  have w := (count_scaled (by norm_num : (0:ℝ)<5)).sub (count_scaled (by norm_num : (0:ℝ)<3))
  filter_upwards [w.eventually (Iio_mem_nhds (by norm_num : (5:ℝ)-3 < 3)),
      eventually_gt_atTop 0] with x h g
  rw [size g.le,sub_mul]
  apply le_of_lt
  apply (div_lt_iff₀ g).mp
  rw [sub_div]
  exact h

theorem row_card (X N : ℕ) : (rows X N).card ≤ (box X).card := by
  refine card_le_card_of_injOn (fun m => N-m) (fun m h => (mem_filter.mp h).2) ?_
  intro i hi j hj eq
  have g := (box_nat (mem_filter.mp hi).2).2.1
  have z := (box_nat (mem_filter.mp hj).2).2.1
  change N-i=N-j at eq
  omega

def rich (X i : ℕ) := singularSeries (2*i) * (2*i:ℝ) / (73 * Real.log (2*i:ℝ)^2) <
      ((rows X (2*i)).card:ℝ)

def selected (X : ℕ) := (halves X).filter (rich X)

theorem split_cost (n : 8 ≤ X) (e₀ : (box X).card * Real.log X ≤ 3*X)
    (t₀ : i ∈ halves X) :
    73 * ((rows X (2*i)).card:ℝ) * Real.log X ^ 2 ≤ (10*X:ℝ) * singularSeries (2*i) +
      (if rich X i then 219 * X * Real.log X else 0) := by
  have x₁ : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have l₁ := Real.log_pos x₁
  split
  · have k₁ := (Nat.cast_le.mpr (row_card X (2*i)) : ((rows X (2*i)).card:ℝ) ≤ (box X).card)
    have w := (mul_le_mul_of_nonneg_right k₁ l₁.le).trans e₀
    linarith only [mul_le_mul_of_nonneg_right w l₁.le,
      mul_pos (zero_lt_one.trans x₁) (singularSeries_pos (2*i))]
  · rename_i h
    rw [add_zero]
    unfold rich at h
    have b₁ := not_lt.mp h
    have z := mem_Ioc.mp t₀
    have y₁ : (X:ℝ) ≤ 2*i := by exact_mod_cast (by omega : X ≤ 2*i)
    have y₂ : (2:ℝ)*i ≤ 10*X := by exact_mod_cast (by omega : 2*i ≤ 10*X)
    have z₁ := Real.log_le_log (by linarith : 0 < (X:ℝ)) y₁
    have y₃ := l₁.trans_le z₁
    have z₂ := (le_div_iff₀ (by positivity : 0 < 73*Real.log (2*i:ℝ)^2)).mp b₁
    have z₃ := pow_le_pow_left₀ l₁.le z₁ 2
    linarith only [z₂,mul_le_mul_of_nonneg_left z₃ (Nat.cast_nonneg (α:=ℝ) (rows X (2*i)).card),
      mul_le_mul_of_nonneg_right y₂ (singularSeries_pos (2*i)).le]

theorem abundance : ∀ᶠ X : ℕ in atTop, (X:ℝ)/(500*Real.log X) < (selected X).card := by
  filter_upwards [sample_volume,eventually_ge_atTop 8,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ceiling] with X h n v
  have x₁ : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have l₁ := Real.log_pos x₁
  rw [←row_sum n] at h
  have t := sum_le_sum (fun i hi => split_cost n v (i:=i) hi)
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum,←mul_sum] at t
  have d : ∑ i ∈ halves X, singularSeries (2*i) ≤ 7*(X:ℝ) := interval_mean X
  have z := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 10*(X:ℝ))
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (zero_lt_one.trans x₁).le
  unfold selected
  linarith only [h,t,z,sq_pos_of_pos (zero_lt_one.trans x₁)]

#print axioms row_card
#print axioms abundance

end ZwsAudit
end
