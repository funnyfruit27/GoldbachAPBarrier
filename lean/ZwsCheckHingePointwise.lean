import ZwsCheckHingeAP

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem save_power (hn : 1 ≤ n) (hl : 0 < Real.log n)
    (hx : x+y ≤ 1) (h : K* Real.log n^j ≤ (n:ℝ)^y) :
    K*(n:ℝ)^x ≤ tol n j := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [tol,le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^x)).trans ?_
  rw [← Real.rpow_add (by linarith : (0:ℝ)<n), add_comm]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hx

theorem hinge_estimate (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
      ∀ x : ℝ, 1/100 ≤ x → x ≤ 4999/10000 →
        |score n a b (ramp x) - expected a b * sigma n| ≤ 2 * tol n j := by
  obtain ⟨K,hK,hr⟩ := rows g
  obtain ⟨D,hD,hm⟩ := row_main g (by norm_num : (0:ℝ)<1/400)
  filter_upwards [slow K (3+j) (by norm_num : (0:ℝ)<1/10000),
    slow D j (by norm_num : (0:ℝ)<1/400)] with n h1 h2 he a b hw x hx hu
  have hn : 1 ≤ n := by have := hw.large; omega
  have hl : 0 < Real.log n := by linarith only [hw.high]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp := ap_bound hw (hr hw) (by rw [apErr]; positivity) (by linarith only [hu] : x ≤ 1/2)
  rw [pow_add,← mul_assoc] at h1
  have h3 := save_power hn hl (x:=x+1/2) (K:=K*Real.log n^3)
    (y:=1/10000) (j:=j) (by linarith only [hu]) h1
  have h4 := save_power hn hl (x:=1+(-x/2+1/400)) (y:=1/400) (by linarith only [hx]) h2
  rw [Real.rpow_add hn0,← Real.sqrt_eq_rpow] at h3
  rw [Real.rpow_add hn0,Real.rpow_one] at h4
  refine (abs_sub_le _ (expected a b * average n x) _).trans ?_
  rw [two_mul (tol n j)]
  refine add_le_add (hp.trans ((le_of_eq ?_).trans h3)) ?_
  · unfold apErr
    ring
  rw [← mul_sub (expected a b),abs_mul,abs_of_nonneg (expected_range hw).1]
  refine (mul_le_mul (expected_range hw).2
    (hm n x (by have := hw.large; omega) he hx hu) (abs_nonneg _) (Nat.cast_nonneg n)).trans ?_
  rw [mul_left_comm]
  exact h4

#print axioms hinge_estimate

end ZwsAudit.Hinge
end
