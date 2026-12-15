import ZwsCheckPack

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! A lower bound for the number of ordered prime and balanced partner samples. -/

theorem uniform_boxes :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ factors X,
      (3:ℝ)*X*(1/(r:ℝ)) ≤ (box (X/r:ℝ)).card * Real.log X := by
  obtain ⟨y₀,hy⟩ := eventually_atTop.mp supply
  have z : Tendsto (fun X : ℕ => Real.sqrt X) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1, z.eventually (eventually_ge_atTop y₀)]
    with X w k₁
  intro r u
  obtain ⟨t,a₁,b₁⟩ := factor_spec u
  have x : 1 < (X:ℝ) := by exact_mod_cast w
  have r₁ : 0 < (r:ℝ) := by exact_mod_cast t.pos
  have v₁ : y₀ ≤ (X:ℝ)/r := by
    refine (le_div_iff₀ r₁).mpr ?_
    rw [hi,←Real.sqrt_eq_rpow] at b₁
    exact (mul_le_mul k₁ b₁ r₁.le (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (by positivity)).le
  have f := hy _ v₁
  have v₂ : Real.log (X/r:ℝ) ≤ 3/5 * Real.log X := by
    have g := Real.log_lt_log (by positivity) a₁
    rw [Real.log_rpow (by positivity),lo] at g
    rw [Real.log_div (by positivity) r₁.ne']
    linarith [Real.log_pos x]
  have j := mul_le_mul_of_nonneg_left v₂ (Nat.cast_nonneg (α:=ℝ) (box (X/r:ℝ)).card)
  rw [←mul_div_assoc, mul_one]
  have k₀ : 0 ≤ (X:ℝ)/r := by positivity
  rw [mul_div_assoc]
  linarith only [j,f,k₀]

theorem product_volume :
    ∀ᶠ X : ℕ in atTop, (51:ℝ)/100*X ≤ (products X).card * Real.log X := by
  filter_upwards [reciprocals,uniform_boxes] with X a₁ b₁
  have k₁ := sum_le_sum b₁
  rw [←sum_mul,←mul_sum,←card_products] at k₁
  refine le_trans ?_ k₁
  linarith only [mul_le_mul_of_nonneg_left a₁ (Nat.cast_nonneg (α:=ℝ) X)]

theorem sample_volume :
    ∀ᶠ X : ℕ in atTop,
      969/1000*(X:ℝ)^2 ≤ (box X).card * ((products X).card:ℝ) * Real.log X ^ 2 := by
  filter_upwards [product_volume,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually supply] with X v₁ v₂
  have x₁ : 19/10*(X:ℝ) ≤ (box X).card * Real.log X := v₂
  have x₂ := mul_le_mul x₁ v₁ (by positivity) ((by positivity : 0 ≤ 19/10*(X:ℝ)).trans x₁)
  linarith only [x₂]

#print axioms sample_volume

end ZwsAudit
end
