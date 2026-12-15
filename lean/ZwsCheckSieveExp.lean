import ZwsCheckSieveCore

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j k h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {c : ℝ}

theorem sw_power (m : ℕ) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ 2*y →
      Real.exp (-c * Real.sqrt y) ≤ D / x^m := by
  let d := ((2*m).factorial : ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d * 2^m / (c^2)^m,by positivity,?_⟩
  intro x y hx hy hz
  have h := Real.pow_div_factorial_le_exp (c * Real.sqrt y) (by positivity) (2*m)
  rw [pow_mul,mul_pow, Real.sq_sqrt hy] at h
  have ht := (div_le_iff₀ hd).mp h
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hz m)
    (pow_nonneg (sq_nonneg c) m)
  rw [neg_mul,Real.exp_neg,div_div,inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  rw [mul_comm ((c^2)^m)]
  refine hu.trans ?_
  rw [mul_pow 2 y]
  rw [mul_pow (c^2) y] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^m)]

theorem high_uniform (A m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y z : ℝ, 4 ≤ x → 2 ≤ y → Real.log y ≤ x →
      x ≤ Real.log y + 1 → y ≤ z → ∀ q a : ℕ, 1 ≤ q → (q:ℝ) ≤ x^A → a.Coprime q →
      |thetaAP y q a - y/q.totient| ≤ K*z/x^m := by
  obtain ⟨C,hC,c,hc,hs⟩ := siegelWalfisz_thetaAP siegelWalfisz (↑(2*A:ℕ)) (by positivity)
  obtain ⟨D,hD,hd⟩ := sw_power m hc
  refine ⟨C*D,by positivity,?_⟩
  intro x y z hx hy _ hl hz q a hq hq' ha
  have hxy : (q:ℝ) ≤ Real.log y ^ (↑(2*A:ℕ):ℝ) := by
    rw [Real.rpow_natCast, pow_mul]
    exact hq'.trans (pow_le_pow_left₀ (by linarith) (by nlinarith) _)
  refine (hs y q a hy hq hxy ha).trans ?_
  have he := hd x (Real.log y) (by linarith) (by linarith) (by linarith)
  have hz' : 0 < z := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hz hC.le) he
    (Real.exp_pos _).le (by positivity)).trans ?_
  exact le_of_eq (by ring)

#print axioms sw_power
#print axioms high_uniform

end ZwsAudit.Sieve
end
