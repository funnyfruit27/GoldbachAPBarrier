import ZwsCheckCapLimit

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def integralCost (x : ℝ) := -2 * Real.log (1-2*x)

theorem integral_lower (ht : t ≤ x) (hx : x < 1/2) :
    4*(x-t)/(1-2*t) ≤ integralCost x - integralCost t := by
  have h1 : 0 < 1-2*x := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h
  have he : 4*(x-t)/(1-2*t) = -2 * ((1-2*x)/(1-2*t)-1) := by
    rw [div_sub_one h2.ne',← mul_div_assoc]
    ring
  rw [he,integralCost,integralCost]
  linarith

theorem integral_pos (ht : 0 < t) (hx : t < 1/2) : 0 < integralCost t := by
  have h := integral_lower (t:=0) ht.le hx
  have he : integralCost 0 = 0 := by simp [integralCost]
  simp only [he,sub_zero,mul_zero,div_one] at h
  exact (mul_pos (by norm_num : (0:ℝ)<4) ht).trans_le h

theorem integral_cell (ht : t < x) (hx : x ≤ H) (hh : H < 1/2)
    (he : 0 < ε) (hs : 8*(x-t) < ε*(1-2*H)^2) :
    cost t x < integralCost x - integralCost t + ε*(x-t) := by
  have h1 : 0 < 1-2*x := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h3 : 0 < x-t := by linarith
  have h4 : (1-2*H)^2 ≤ (1-2*x)*(1-2*t) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) h1.le
  have h5 := hs.trans_le (mul_le_mul_of_nonneg_left h4 he.le)
  refine lt_of_lt_of_le ?_ (add_le_add_left (integral_lower ht.le (by linarith)) _)
  rw [cost]
  rw [← sub_lt_iff_lt_add',div_sub_div _ _ h1.ne' h2.ne',div_lt_iff₀ (mul_pos h1 h2)]
  linarith only [mul_lt_mul_of_pos_left h5 h3]

#print axioms integral_cell

end ZwsAudit.Cap
end
