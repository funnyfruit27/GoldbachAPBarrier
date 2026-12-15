import ZwsCheckFlipAffine

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def amount (n : ℕ) (U : Finset ℕ) (K α : ℝ) (r : ℕ) :=
  Cap.errors n (Cap.level n α) U (lineE n r K)

theorem root_ratio (hx : (r:ℝ) ≤ (n:ℝ)^x) (hn : 1 ≤ n) :
    Real.sqrt (n/r:ℕ) * r ≤ (n:ℝ)^((1+x)/2) := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_eq_mul_one_div,Real.rpow_mul h0.le,← Real.sqrt_eq_rpow,Real.rpow_add h0,Real.rpow_one]
  have hr' : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have he : Real.sqrt (n/r:ℕ)*r = Real.sqrt ((↑(n/r:ℕ):ℝ)*(r:ℝ)^2) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hr']
  rw [he]
  refine Real.sqrt_le_sqrt ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul (by exact_mod_cast Nat.div_mul_le_self n r) hx hr' h0.le

theorem lineE_cap (hn : 1 ≤ Real.log n) (hr : r ≤ n) (hp : 1 ≤ r)
    (hk : 0 ≤ K) :
    lineE n r K ≤ (1+2*K) * Real.sqrt (n/r:ℕ) * Real.log n^2 := by
  have hx : 1 ≤ (↑(n/r:ℕ):ℝ) := by exact_mod_cast Nat.div_pos hr hp
  have h1 : 1 ≤ Real.sqrt (n/r:ℕ) := Real.one_le_sqrt.mpr hx
  have h2 := Real.log_le_log (by linarith : (0:ℝ)<(n/r:ℕ))
    (Nat.cast_le.mpr (Nat.div_le_self n r))
  have h3 := pow_le_pow_left₀ (Real.log_nonneg hx) h2 2
  have h4 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0:ℝ) ≤ 2*K*Real.sqrt (n/r:ℕ))
  have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log n))
  unfold lineE apErr
  nlinarith only [h4,h5,hn]

theorem fee (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) (hr : 1 ≤ r) (hu : r ≤ n)
    (hx : (r:ℝ) ≤ (n:ℝ)^x) (hk : 0 ≤ K) (U : Finset ℕ) (α : ℝ) :
    amount n U K α r * r ≤
      (2^U.card*(1+2*K)*Real.log n^4)*(n:ℝ)^(2*α+(1+x)/2) := by
  have h := lineE_cap hl hu hr hk
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (Cap.level n α:ℝ) ≤ (n:ℝ)^α := Nat.floor_le (by positivity)
  have h1 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r)
  have h2 := mul_le_mul_of_nonneg_left (root_ratio hx hn)
    (by positivity : 0 ≤ (1+2*K)*Real.log n^2)
  have h3 : lineE n r K * r ≤ (1+2*K)*Real.log n^2*(n:ℝ)^((1+x)/2) := by
    linarith only [h1,h2]
  have h4 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) h3
    (mul_nonneg (lineE_nn n r hk) (Nat.cast_nonneg r)) (by positivity)
  rw [amount,Cap.errors,expense,Real.rpow_add h0,two_mul α,Real.rpow_add h0]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (2:ℝ)^U.card * Real.log n^2)]

#print axioms fee

end ZwsAudit.Flip
end
