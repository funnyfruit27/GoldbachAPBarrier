import ZwsCheckSieveFundamental

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ}

structure Window (n a b : ℕ) : Prop where
  large : 16 ≤ n
  high : 8 ≤ Real.log n
  lower : n ≤ 2*a
  sorted : a ≤ b
  upper : b ≤ n-2

def samples (a b : ℕ) := (Ioc a b).filter Nat.Prime
def logWeight (p : ℕ) : ℝ := Real.log p
def expected (a b : ℕ) : ℝ := (b:ℝ)-a

theorem Window.ab (hw : Window n a b) : 2 ≤ a ∧ a ≤ b ∧ b ≤ n :=
  ⟨by have := hw.large; have := hw.lower; omega, hw.sorted, hw.upper.trans (Nat.sub_le _ _)⟩

theorem Window.endpoint (hw : Window n a b) (hl : a ≤ j) (hu : j ≤ b) :
    (2:ℝ) ≤ j ∧ (j:ℝ) ≤ n ∧ Real.log n ≤ Real.log j + 1 ∧ Real.log j ≤ Real.log n := by
  have hj : (2:ℝ) ≤ j := by exact_mod_cast hw.ab.1.trans hl
  have hk : (j:ℝ) ≤ n := by exact_mod_cast hu.trans hw.ab.2.2
  have h : (n:ℝ) ≤ 2*j := by
    exact_mod_cast hw.lower.trans (Nat.mul_le_mul_left 2 hl)
  have ha := Real.log_le_log (by linarith : (0:ℝ)<n) h
  rw [Real.log_mul (by norm_num) (by linarith)] at ha
  exact ⟨hj, hk, by linarith [Real.log_two_lt_d9], Real.log_le_log (by linarith) hk⟩

theorem Window.above (hw : Window n a b) (hq : (q:ℝ) ≤ Real.log n) : q < a := by
  obtain ⟨ha, _, hl, _⟩ := hw.endpoint le_rfl hw.sorted
  have h : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hl' := Real.quadratic_le_exp_of_nonneg h
  rw [Real.exp_log (by linarith)] at hl'
  exact_mod_cast (show (q:ℝ) < a by nlinarith [hw.high])

theorem sw_exp (hx : 0 < x) (hc : 0 < t) (hy : 0 ≤ y) (hz : x ≤ 2*y) :
    Real.exp (-t * Real.sqrt y) ≤ (4 / t^2) / x := by
  rw [neg_mul, Real.exp_neg]
  have h := Real.quadratic_le_exp_of_nonneg
    (mul_nonneg hc.le (Real.sqrt_nonneg y))
  rw [mul_pow, Real.sq_sqrt hy] at h
  have hd : t^2 * x ≤ 4 * Real.exp (t * Real.sqrt y) := by
    nlinarith only [h, mul_nonneg hc.le (Real.sqrt_nonneg y),
      mul_le_mul_of_nonneg_left hz (sq_nonneg t)]
  rw [div_div, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem sw_endpoints : ∃ K : ℝ, 0 < K ∧ ∀ {n a b : ℕ}, Window n a b →
    ∀ j : ℕ, a ≤ j → j ≤ b → ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log n → n.Coprime q →
    |thetaAP j q n - (j:ℝ)/q.totient| ≤ K*n/Real.log n := by
  obtain ⟨C,hC,c,hc,h⟩ := siegelWalfisz_thetaAP siegelWalfisz 2 (by norm_num)
  refine ⟨C*(4/c^2), by positivity, ?_⟩
  intro n a b hw j hj hj' q hq hx hcop
  obtain ⟨ha, hb, hl, _⟩ := hw.endpoint hj hj'
  have ht := hw.high
  have hy : 0 ≤ Real.log j := by linarith
  have hk : (q:ℝ) ≤ Real.log j ^ (2:ℝ) := by rw [Real.rpow_two]; nlinarith
  refine (h j q n ha hq hk hcop).trans ?_
  calc
    _ ≤ C*n*((4/c^2)/Real.log n) := by
      have := sw_exp (by linarith : 0 < Real.log n) hc hy (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb hC.le) this (Real.exp_pos _).le
        (by positivity)
    _ = _ := by ring

#print axioms Window.above
#print axioms sw_exp
#print axioms sw_endpoints

end ZwsAudit.Sieve
end
