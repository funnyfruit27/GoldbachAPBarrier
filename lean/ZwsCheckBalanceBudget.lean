import ZwsCheckBalanceReciprocal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem price_point (h : Price n) (h1 : 1 ≤ m) (h2 : m ≤ n) :
    |localMass n m| ≤ Real.log n ^ 2 * (m:ℝ)⁻¹ := by
  rw [localMass]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact h m h1 h2
  rw [abs_zero]
  positivity

theorem product_price (h : Price n) (h1 : 1 ≤ d) (hs : 1 ≤ s) (he : d*s ≤ n) :
    |Λ s * localMass n (d*s)| ≤ (Real.log n ^ 3 * (d:ℝ)⁻¹) * (s:ℝ)⁻¹ := by
  have ht := (Nat.le_mul_of_pos_left s h1).trans he
  have hx : Λ s ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hs : (0:ℝ)<s) (Nat.cast_le.mpr ht))
  rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (mul_le_mul hx (price_point h (Nat.mul_pos h1 hs) he)
    (abs_nonneg _) (Real.log_natCast_nonneg n)).trans ?_
  rw [Nat.cast_mul,mul_inv_rev]
  exact le_of_eq (by ring)

theorem price_sum (h : Price n) (hl : 1 ≤ Real.log n) (h1 : 1 ≤ d) (hd : d ≤ n)
    (hu : d*u ≤ n) :
    |∑ s ∈ Icc 1 u, Λ s * localMass n (d*s)| ≤ (2 * Real.log n ^ 4) * (d:ℝ)⁻¹ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht : u ≤ n := (Nat.le_mul_of_pos_left u h1).trans hu
  have h0 : 0 < Real.log n := by linarith
  calc
    _ ≤ ∑ s ∈ Icc 1 u, (Real.log n ^ 3 * (d:ℝ)⁻¹) * (s:ℝ)⁻¹ := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp hs
      exact product_price h h1 ha ((Nat.mul_le_mul_left d hb).trans hu)
    _ ≤ Real.log n ^ 3 * (d:ℝ)⁻¹ * (2 * Real.log n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((inverse_sum (h1.trans hd) ht).trans (by linarith))
        (by positivity)
    _ = _ := by ring

theorem cost_bound (h : Price n) (hl : 1 ≤ Real.log n) (h1 : 1 ≤ d) (hd : d ≤ n)
    (hu : d*u ≤ n) :
    |correction n u d| ≤ (3 * Real.log n ^ 4) * (d:ℝ)⁻¹ := by
  have ht := Real.log_le_log (by exact_mod_cast h1 : (0:ℝ)<d) (Nat.cast_le.mpr hd)
  have h0 : 0 < Real.log n := by linarith
  rw [correction]
  refine (abs_add_le _ _).trans ((add_le_add (b:=Real.log n * (Real.log n ^ 2 * (d:ℝ)⁻¹)) ?_ (price_sum h hl h1 hd hu)).trans ?_)
  · rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg d)]
    exact mul_le_mul ht (price_point h h1 hd) (abs_nonneg _) h0.le
  have hx := mul_le_mul_of_nonneg_right (show Real.log n ^ 3 ≤ Real.log n ^ 4 from
    pow_le_pow_right₀ hl (by norm_num)) (by positivity : 0 ≤ (d:ℝ)⁻¹)
  linarith only [hx]

#print axioms price_point
#print axioms product_price
#print axioms price_sum
#print axioms cost_bound

end ZwsAudit.Balance
end
