import ZwsCheckZeroTransfer

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def ramCut (v : ℕ) := v^64

structure Scale (n u v : ℕ) (x : ℝ) : Prop where
  test : Restrict n v
  big : (1:ℝ) ≤ Real.log n
  log : Real.log n ≤ v
  size : (v:ℝ)^1024 ≤ Real.sqrt (Real.sqrt n)
  floorBound : (v:ℝ)^200 ≤ Real.sqrt u
  pos : 0 < x
  range : x ≤ v
  top : (u:ℝ)^2 * Real.log n ^ 3 * x ≤ Real.sqrt n

theorem Scale.vpos (h : Scale n u v x) : 1 ≤ v := by exact_mod_cast h.test.large
theorem Scale.vge (h : Scale n u v x) : (1:ℝ) ≤ v := h.test.large
theorem Scale.left (h : Scale n u v x) : (v:ℝ)^400 ≤ u := by
  have hx := pow_le_pow_left₀ (by positivity) h.floorBound 2
  rwa [← pow_mul,Real.sq_sqrt (Nat.cast_nonneg u)] at hx

theorem Scale.sqrt_bound (h : Scale n u v x) : (v:ℝ)^2048 ≤ Real.sqrt n := by
  have hx := pow_le_pow_left₀ (by positivity) h.size 2
  rwa [← pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _)] at hx

theorem Scale.enough (h : Scale n u v x) : 1 ≤ ramCut v ∧ ramCut v ≤ u := by
  unfold ramCut
  constructor
  · exact_mod_cast (one_le_pow₀ h.vge (n:=64))
  · exact_mod_cast ((pow_le_pow_right₀ h.vge (by decide : 64 ≤ 400)).trans h.left)

theorem Scale.u_ge (h : Scale n u v x) : v ≤ u := by
  exact_mod_cast ((show (v:ℝ) ≤ (v:ℝ)^400 from
    (pow_one _).symm.trans_le (pow_le_pow_right₀ h.vge (by decide : 1 ≤ 400))).trans h.left)

theorem cut_eq (v : ℕ) : (ramCut v:ℝ) = (v:ℝ)^64 := by simp [ramCut]
theorem cut_root (v : ℕ) : (ramCut v:ℝ)^(1/8:ℝ) = (v:ℝ)^8 := by
  rw [cut_eq,← Real.rpow_natCast (v:ℝ) 64,← Real.rpow_mul (by positivity)]
  norm_num

theorem Scale.wide_est (h : Scale n u v x) (H : ℝ) :
    wide (ramCut v) (H * apErr n) v ≤ (H+2) * apErr n := by
  have hh : (ramCut v:ℝ)^3 * v ≤ apErr n := by
    rw [cut_eq,← pow_mul,← pow_succ,apErr]
    exact ((pow_le_pow_right₀ h.vge (by decide : 64*3+1 ≤ 2048)).trans h.sqrt_bound).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.big))
  unfold wide
  linarith only [hh]

theorem Scale.narrow_est (h : Scale n u v x) :
    Real.log n ^ 3 * narrow n (ramCut v) v ≤ (n:ℝ)/x := by
  have hv : (0:ℝ) < v := zero_lt_one.trans_le h.vge
  have hl := Real.log_natCast_nonneg n
  have hx := h.pos
  rw [narrow,cut_eq,le_div_iff₀ hx]
  have hh : Real.log n ^ 3 * x ≤ (v:ℝ)^62 := by
    refine le_trans (mul_le_mul (pow_le_pow_left₀ hl h.log 3) h.range hx.le (by positivity)) ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ h.vge (by decide)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]

#print axioms cut_root
#print axioms Scale.wide_est
#print axioms Scale.narrow_est

end ZwsAudit.Zero
end
