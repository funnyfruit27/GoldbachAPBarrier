import ZwsCheckCentre

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

open SpectralChen.Wave
def mainRate : ℝ := c*b/2

theorem weighted_near (v : 1 ≤ n) (l : 2 ≤ Real.log n)
    (h : Regular n (n / Real.log n)) :
    |logMass n / singularSeries n - (n:ℝ)/4| ≤ 2 * ((n:ℝ) / Real.log n) := by
  have w := slice_bounds v
  have g := h _ _ w.1 w.2.1
  change |logMass n / singularSeries n - ((right n - left n:ℕ):ℝ)| ≤ _ at g
  have a : 0 < (n:ℝ) := by exact_mod_cast v
  have p : 1 ≤ (n:ℝ) / Real.log n :=
    (one_le_div (by linarith : 0 < Real.log n)).mpr (by linarith [Real.log_le_sub_one_of_pos a])
  rw [abs_le] at g ⊢
  constructor <;> linarith only [g,w.2.2.1,w.2.2.2,p]

theorem count_near (v : 1 ≤ n) (l : 16 ≤ Real.log n)
    (h : Regular n (n / Real.log n)) :
    |unweighted n / singularSeries n / n - 1/4| ≤ 4 / Real.log n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast v
  have u : 0 < Real.log n := by linarith
  have y := singularSeries_pos n
  have g := abs_le.mp (weighted_near v (by linarith) h)
  have e := counts_vs_logs v (by linarith)
  have e₁ := div_le_div_of_nonneg_right e.1 y.le
  have e₂ := div_le_div_of_nonneg_right e.2 y.le
  rw [mul_div_assoc,mul_div_assoc] at e₂
  have p : Real.log n * ((n:ℝ)/Real.log n) = n := by field_simp
  have w : unweighted n / singularSeries n - (n:ℝ)/4 ≤ 4*((n:ℝ) / Real.log n) := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.log n-4 by linarith)
    linarith only [mul_le_mul_of_nonneg_left g.2 u.le,e₂,p,
      mul_le_mul_of_nonneg_right l (show 0 ≤ (n:ℝ)/Real.log n by positivity)]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hn]
    have h₀ : 0 ≤ (n:ℝ)/Real.log n := by positivity
    rw [add_mul,neg_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith only [h₀,g.1,e₁]
  · rw [sub_le_iff_le_add,div_le_iff₀ hn,add_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith only [w]

theorem ratio_formula (u : 1024 ≤ n) :
    both n / H n = (2*c*b)*(unweighted n / singularSeries n / n) := by
  have a : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have h := Real.log_pos a
  have s := singularSeries_pos n
  have z := zero_lt_one.trans a
  rw [paired u,H,scale,unweighted]
  field_simp

theorem score_near (u : 1024 ≤ n) (l : 16 ≤ Real.log n)
    (h : Regular n (n / Real.log n)) :
    |both n/H n - mainRate| ≤ 1 / (2*Real.log n) := by
  have v := count_near (by omega : 1≤n) l h
  have y := mul_le_mul_of_nonneg_left v (show 0≤2*c*b by
    exact mul_nonneg (mul_nonneg (by norm_num) c_pos.le) b_pos.le)
  have z : 0 < Real.log n := by linarith
  rw [ratio_formula u,mainRate,show ∀ x : ℝ, 2*c*b*x-c*b/2 = (2*c*b)*(x-1/4)
      from fun x => by ring,abs_mul,abs_of_pos (mul_pos (mul_pos (by norm_num) c_pos) b_pos)]
  refine y.trans ?_
  field_simp
  norm_num [c,b,gap]

#print axioms count_near
#print axioms score_near

end ZwsAudit.Windows
end
