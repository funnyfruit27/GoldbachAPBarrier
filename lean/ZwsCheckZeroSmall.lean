import ZwsCheckZeroBounds

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem Scale.power_loss (h : Scale n u v x) :
    primeCost n u ≤ 18 * ((n:ℝ)/x) := by
  have hl := Real.log_natCast_nonneg n
  have hx := h.pos
  have hv : (0:ℝ) < v := zero_lt_one.trans_le h.vge
  have hu : 0 < Real.sqrt u := (by positivity : 0 < (v:ℝ)^200).trans_le h.floorBound
  have h1 : Real.log n ^ 2 * x ≤ Real.sqrt n := by
    refine (mul_le_mul (pow_le_pow_left₀ hl h.log 2) h.range hx.le (sq_nonneg _)).trans ?_
    rw [← pow_succ]
    exact (pow_le_pow_right₀ h.vge (by decide : 2+1 ≤ 2048)).trans h.sqrt_bound
  have h2 : Real.log n ^ 3 * x ≤ Real.sqrt u := by
    refine (mul_le_mul (pow_le_pow_left₀ hl h.log 3) h.range hx.le (by positivity)).trans ?_
    rw [← pow_succ]
    exact (pow_le_pow_right₀ h.vge (by decide : 3+1 ≤ 200)).trans h.floorBound
  have h3 : Real.sqrt n * (Real.log n^2 * x) ≤ n :=
    (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg n)).trans
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).le
  have h4 : (n:ℝ) * (Real.log n^3 * x) ≤ n * Real.sqrt u :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : 16 * (n:ℝ) * Real.log n^3 / Real.sqrt u ≤ 16 * ((n:ℝ)/x) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hu hx]
    linarith only [h4]
  have h6 : 2 * Real.sqrt n * Real.log n^2 ≤ 2 * ((n:ℝ)/x) := by
    rw [← mul_div_assoc,le_div_iff₀ hx]
    linarith only [h3]
  unfold primeCost
  linarith only [h5,h6]

theorem Scale.typeI_est (h : Scale n u v x) (hH : 0 ≤ H) :
    typeI n u (ramCut v) (H * apErr n) v ≤ (3*(H+2)+22) * ((n:ℝ)/x) := by
  have hl := Real.log_natCast_nonneg n
  have hx := h.pos
  have h1 := mul_le_mul_of_nonneg_left (h.wide_est H)
    (by positivity : 0 ≤ 3*(u:ℝ)^2 * Real.log n)
  have h2 : 3*(u:ℝ)^2 * Real.log n * ((H+2)*apErr n) ≤ 3*(H+2) * ((n:ℝ)/x) := by
    have ht := (mul_le_mul_of_nonneg_left h.top (Real.sqrt_nonneg n)).trans
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).le
    rw [apErr,← mul_div_assoc,le_div_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*(H+2))]
  unfold typeI
  linarith only [h1,h2,h.narrow_est,h.power_loss]

theorem Scale.rate_est (h : Scale n u v x) (hK : 0 ≤ K) :
    (v:ℝ)^3 * rowRate n u (ramCut v) K v ≤ 2*K+3+cap := by
  have hv : (0:ℝ) < v := zero_lt_one.trans_le h.vge
  have hl := Real.log_natCast_nonneg n
  have hu : 0 < Real.sqrt u := (by positivity : 0 < (v:ℝ)^200).trans_le h.floorBound
  have hh : (v:ℝ)^3 * ((ramCut v:ℝ)^3 * Real.log n^2) ≤ Real.sqrt u := by
    rw [cut_eq,← pow_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl h.log 2) (by positivity : 0 ≤ (v:ℝ)^(64*3))) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact (pow_le_pow_right₀ h.vge (by decide : 3+(64*3+2) ≤ 200)).trans h.floorBound
  rw [rowRate,mul_add,cut_root]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*K+3)]
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.vge (by decide : 4 ≤ 8)) cap_nn]

theorem Scale.typeII_est (h : Scale n u v x) (hK : 0 ≤ K) :
    typeII n u (ramCut v) K v ≤ 2*(2*K+3+cap) * ((n:ℝ)/x) := by
  have hv := zero_le_one.trans h.vge
  have hl := Real.log_natCast_nonneg n
  have hr := rate_nn hK hv n u (ramCut v)
  have hx := h.pos
  have hh : (v:ℝ) * (1+Real.log n) * x ≤ 2*(v:ℝ)^3 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [h.log,h.vge] :
      1+Real.log n ≤ 2*v) hv) h.range hx.le (by positivity)).trans (le_of_eq (by ring))
  rw [typeII,← mul_div_assoc,le_div_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right hh
    (mul_nonneg (Nat.cast_nonneg n) hr),mul_le_mul_of_nonneg_left (h.rate_est hK) (Nat.cast_nonneg n)]

#print axioms Scale.typeI_est
#print axioms Scale.typeII_est

end ZwsAudit.Zero
end
