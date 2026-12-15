import ZwsCheckOld
import ZwsCheckPrefix
import ZwsCheckPairs

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! A positive proportion of admissible even moduli need no hypothesis
to beat both signed tests. First count rows, then bound concentration. -/
variable {X i : ℕ}

def abundant (X : ℕ) := (halves X).filter (fun i => H (2*i) / 100 < both (2*i))

theorem row_volume :
    ∀ᶠ X : ℕ in atTop, 214/1000*(X:ℝ)^2 ≤
      (∑ i ∈ halves X, both (2*i)) * Real.log X^2 := by
  filter_upwards [box_overflow,eventually_ge_atTop 1024] with X z n
  have e₁ := total_box (by omega : 8 ≤ X)
  have e₂ : ((distinctBox X).card:ℝ) ≤ ∑ i ∈ halves X, ((hits (2*i)).card:ℝ) :=
    by exact_mod_cast e₁
  have c₀ : 214/1000 ≤ c*b * (357/100) := by norm_num [c,b,gap]
  have eq : (∑ i ∈ halves X, both (2*i)) = (∑ i ∈ halves X, ((hits (2*i)).card:ℝ)) * (c*b) := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => paired (by have h := mem_Ioc.mp hi; omega)
  rw [eq]
  have u₀ := mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_right e₂ (sq_nonneg _))) (mul_nonneg c_pos.le b_pos.le)
  linarith only [u₀,mul_le_mul_of_nonneg_right c₀ (sq_nonneg (X:ℝ))]

theorem scaled_H (n : 1 < X) (h : i ∈ halves X) :
    H (2*i) * Real.log X^2 ≤ 5 * X * singularSeries (2*i) := by
  obtain ⟨v,w⟩ := mem_Ioc.mp h
  have e : 1 < (X:ℝ) := by exact_mod_cast n
  have l : (X:ℝ) ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show X≤2*i by omega)
  have p₀ : ((2*i:ℕ):ℝ) ≤ 10*X := by exact_mod_cast (show 2*i≤10*X by omega)
  have a₀ := Real.log_pos e
  have a₁ := Real.log_le_log (by linarith) l
  have a₂ := mul_le_mul_of_nonneg_left p₀ (singularSeries_pos (2*i)).le
  have a₃ := a₀.trans_le a₁
  unfold H scale
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have u := mul_le_mul_of_nonneg_right a₂ (sq_nonneg (Real.log X))
  have z := singularSeries_pos (2*i)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀.le a₁ 2)
    (by positivity : 0 ≤ 10*(X:ℝ)*singularSeries (2*i))
  linarith only [u,g]

theorem row_budget :
    ∀ᶠ X : ℕ in atTop, (∑ i ∈ halves X, both (2*i)) * Real.log X^2 ≤
      1/20*X*(∑ i ∈ halves X, singularSeries (2*i)) +
      6*X*(∑ i ∈ abundant X, singularSeries (2*i)) := by
  obtain ⟨d,h⟩ := eventually_even_iff.mp absolute_ceiling
  filter_upwards [eventually_ge_atTop (max 1024 d)] with X w
  rw [sum_mul,abundant,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have r₁ := mem_Ioc.mp hi
  have n := max_le_iff.mp w
  have v := scaled_H (by omega : 1 < X) hi
  have s₁ := singularSeries_pos (2*i)
  split
  · have b₀ : both (2*i) ≤ total (2*i) := by
      apply le_trans (b:=∑ m ∈ middle (2*i), gain (2*i) m)
      · exact sum_le_sum fun _ _ => min_le_left _ _
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right ..)
    have l := (h (2*i) (by omega) (even_two_mul _)).1
    have u := mul_le_mul_of_nonneg_right (b₀.trans l.le) (sq_nonneg (Real.log X))
    linarith only [v,u,mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) s₁.le]
  · rename_i e₁
    have u := mul_le_mul_of_nonneg_right (not_lt.mp e₁) (sq_nonneg (Real.log X))
    linarith only [v,u]

theorem sigma_mass :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/700 < ∑ i ∈ abundant X, singularSeries (2*i) := by
  filter_upwards [row_volume,row_budget,mean_interval,eventually_gt_atTop 0] with X t₀ t₁ l n
  have u : 0 < (X:ℝ) := by exact_mod_cast n
  have w := mul_le_mul_of_nonneg_left l u.le
  unfold halves at t₁ t₀
  apply lt_of_mul_lt_mul_left _ u.le
  linarith only [t₀,t₁,w,sq_pos_of_pos u]

theorem positive_density :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/20000000 < (abundant X).card := by
  filter_upwards [sigma_mass,eventually_gt_atTop 0] with X h n
  have u : 0 < (X:ℝ) := by exact_mod_cast n
  have a₁ : abundant X ⊆ Icc 1 (5*X) := by
    intro i hi
    have w := mem_Ioc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨by omega,w.2⟩
  have a₂ : (∑ i ∈ abundant X, singularSeries (2*i)^2) ≤ 8*((5*X:ℕ):ℝ) :=
    (sum_le_sum_of_subset_of_nonneg a₁ (fun _ _ _ => sq_nonneg _)).trans (singular_second _)
  push_cast at a₂
  have c₁ := Finset.sum_mul_sq_le_sq_mul_sq (abundant X) (fun _ => (1:ℝ))
    (fun i => singularSeries (2*i))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c₁
  have c₂ := c₁.trans (mul_le_mul_of_nonneg_left a₂ (Nat.cast_nonneg _))
  have c₃ := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  apply lt_of_mul_lt_mul_left _ u.le
  linarith only [c₂,c₃,sq_pos_of_pos u]

#print axioms row_volume
#print axioms sigma_mass
#print axioms positive_density

end ZwsAudit.Nine
end
