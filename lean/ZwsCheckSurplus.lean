import ZwsCheckLabels
import ZwsCheckRegion

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! At arbitrary large scales the narrower window alone contains
more than the published target using only distinct balanced partners. -/

theorem oversupply : ∀ᶠ X : ℕ in atTop, ∃ i ∈ halves X,
    singularSeries (2*i) * (2*i:ℝ) / (73 * Real.log (2*i:ℝ)^2) <
      ((rows X (2*i)).card:ℝ) := by
  filter_upwards [sample_volume,eventually_ge_atTop 8] with X v₁ n
  have x₁ : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have l₁ := Real.log_pos x₁
  rw [←row_sum n] at v₁
  by_contra! b₁
  have h : ∀ i∈halves X, 73 * ((rows X (2*i)).card:ℝ) * Real.log X ^ 2 ≤
      (10*X:ℝ) * singularSeries (2*i) := by
    intro i hi
    have z := mem_Ioc.mp hi
    have y₁ : (X:ℝ) ≤ 2*i := by exact_mod_cast (by omega : X ≤ 2*i)
    have y₂ : (2:ℝ)*i ≤ 10*X := by exact_mod_cast (by omega : 2*i ≤ 10*X)
    have z₁ := Real.log_le_log (by linarith : 0 < (X:ℝ)) y₁
    have z₂ := (le_div_iff₀ (by have := l₁.trans_le z₁; positivity : 0 < 73*Real.log (2*i:ℝ)^2)).mp (b₁ i hi)
    have z₃ := pow_le_pow_left₀ l₁.le z₁ 2
    linarith only [z₂,mul_le_mul_of_nonneg_left z₃ (Nat.cast_nonneg (α:=ℝ) (rows X (2*i)).card),
      mul_le_mul_of_nonneg_right y₂ (singularSeries_pos (2*i)).le]
  have z := sum_le_sum h
  rw [←sum_mul,←mul_sum,←mul_sum] at z
  have cost := mul_le_mul_of_nonneg_left (interval_mean X)
    (by positivity : 0 ≤ (10*X:ℝ))
  unfold halves at z v₁
  linarith only [z,cost,v₁,sq_pos_of_pos (zero_lt_one.trans x₁)]

#print axioms oversupply

end ZwsAudit
end
