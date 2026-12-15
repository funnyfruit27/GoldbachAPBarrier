import ZwsCheckPowers

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- Every interval is allowed to depend on n. Exclude all proper prime
powers and the possible self-pair, before measuring any discrepancy. -/
def Regular (n : ℕ) (δ : ℝ) := ∀ a b : ℕ, a ≤ b → b < n →
    |(∑ p ∈ Ioc a b, actual n p) / singularSeries n - ((b-a:ℕ):ℝ)| ≤ δ

theorem log_small (a : ℕ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * Real.log n ^ a ≤ Real.sqrt n := by
  have ho := (isLittleO_log_rpow_rpow_atTop (a:ℝ)
    (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := K)).mul ho).eventually (gt_mem_nhds (by simp : K*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ)] with n h hn
  change K*((Real.log n)^(a:ℝ)/(n:ℝ)^(1/2:ℝ))<1 at h
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,← mul_div_assoc,
    div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hn))] at h
  exact h.le

theorem leakage_small (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, leakage n ≤ n / Real.log n ^ a := by
  filter_upwards [log_small (a+2) 43, Sampling.log_nat_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℕ)] with n w h v
  have t := zero_lt_one.trans_le h
  have y₀ : (1:ℝ) ≤ n := by exact_mod_cast v
  have y := Real.one_le_sqrt.mpr y₀
  have e : leakage n ≤ 43 * Real.sqrt n * Real.log n ^ 2 := by
    have f : Real.log n ≤ Real.log n ^ 2 := by nlinarith
    unfold leakage
    linarith only [mul_le_mul_of_nonneg_left f (Real.sqrt_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_right y (sq_nonneg (Real.log n))]
  refine e.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have z := mul_le_mul_of_nonneg_right w (Real.sqrt_nonneg (n:ℝ))
  rw [pow_add,←sq,Real.sq_sqrt (Nat.cast_nonneg n)] at z
  linarith only [z]

theorem clean_interval (w : 1 ≤ n) (h : ∀ m, discrepancy n m ≤ t) :
    Regular n (2*t + leakage n) := by
  intro a b u v
  have k := uniform_interval h u v
  have s : Ioc a b ⊆ Icc 1 (n-1) := by
    intro p hp
    have := mem_Ioc.mp hp
    exact mem_Icc.mpr (by omega)
  have z := actual_cost w s
  have f := (div_le_self z.1 (singularSeries_lower n)).trans z.2
  have g := div_nonneg z.1 (singularSeries_pos n).le
  rw [sub_div] at f g
  rw [abs_le] at k ⊢
  constructor <;> linarith only [g,f,k]

theorem regular_of_good (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ block X, n ∉ exceptional X (b+1) →
      Regular n (X/Real.log X^b) := by
  obtain ⟨c,w⟩ := eventually_atTop.mp (leakage_small (b+1))
  filter_upwards [eventually_ge_atTop (max c 1),Sampling.log_nat_top.eventually
    (eventually_ge_atTop 4)] with X v l
  intro n u e
  have r := mem_block.mp u
  have z := max_le_iff.mp v
  have a₀ := z.2.trans r.1
  have l₀ : 0 < Real.log X := by linarith
  have k := Real.log_le_log (by exact_mod_cast z.2 : 0 < (X:ℝ))
    (by exact_mod_cast r.1 : (X:ℝ) ≤ n)
  have h : ∀ m, discrepancy n m ≤ X/Real.log X^(b+1) :=
    fun m => le_of_not_gt fun d => e (mem_filter.mpr ⟨u,m,d⟩)
  have y := (w n (z.1.trans r.1)).trans
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      (by positivity : 0 < Real.log X^(b+1)) (pow_le_pow_left₀ l₀.le k (b+1))).trans
      (div_le_div_of_nonneg_right (show (n:ℝ) ≤ 2*X by exact_mod_cast r.2.1) (by positivity)))
  intro i j a₁ a₂
  refine (clean_interval a₀ h i j a₁ a₂).trans ?_
  refine (add_le_add le_rfl y).trans ?_
  rw [pow_succ,←mul_div_assoc,←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l
    (show 0 ≤ (X:ℝ)*Real.log X^b by positivity)]

#print axioms leakage_small
#print axioms clean_interval
#print axioms regular_of_good

end ZwsAudit.Windows
end
