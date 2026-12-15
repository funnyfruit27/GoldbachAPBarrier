import ZwsCheckHingeRow

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem root_range (hw : Window n a b) (hx : x ≤ 1/2) :
    (n:ℝ)^x ≤ a := by
  have hn : (16:ℝ) ≤ n := by exact_mod_cast hw.large
  have ha : (n:ℝ) ≤ 2*a := by exact_mod_cast hw.lower
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n) hx).trans ?_
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith⟩

theorem ap_bound (hw : Window n a b) (h : GoodRows n a b K) (hK : 0 ≤ K)
    (hx : x ≤ 1/2) :
    |score n a b (ramp x) - expected a b * average n x| ≤
      (n:ℝ)^x * (Real.log n * K) := by
  have hl : 0 < Real.log n := by linarith [hw.high]
  rw [short_score hw,main_rewrite,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ cutoff n x, Real.log n * K := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
      have hd' : d ≤ a := by
        exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hd2 |>.trans (root_range hw hx)
      have hc : |coeff n x d| ≤ Real.log n := by
        have hd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
        have h₁ := (div_le_iff₀ hl).mp ((in_range hl hd1).mp hd)
        rw [coeff,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
        exact (mul_le_of_le_one_left (sub_nonneg.mpr h₁) (Zero.mob_le d)).trans (by nlinarith)
      rw [mul_left_comm (expected a b),← mul_sub,abs_mul]
      exact mul_le_mul hc (h b hw.sorted le_rfl d hd1 hd') (abs_nonneg _) hl.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,cutoff,Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

theorem slow (c : ℝ) (j : ℕ) (hy : 0 < y) :
    ∀ᶠ n : ℕ in atTop, c*(Real.log n)^j ≤ (n:ℝ)^y := by
  have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ) hy).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := c)).mul ho).eventually (gt_mem_nhds (by simp : c*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ)] with n h hn
  change c*((Real.log n)^(j:ℝ)/(n:ℝ)^y)<1 at h
  rw [Real.rpow_natCast,← mul_div_assoc,div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)] at h
  exact h.le

#print axioms ap_bound

end ZwsAudit.Hinge
end
