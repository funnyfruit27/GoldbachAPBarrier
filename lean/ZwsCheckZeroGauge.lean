import ZwsCheckZeroBounds

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def slow (n : ℕ) := (n:ℝ)^(1/8192:ℝ)
def gauge (n : ℕ) := ⌊slow n ^ 2⌋₊

theorem slow_top : Tendsto slow atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8192)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem gauge_cover :
    ∀ᶠ n : ℕ in atTop, slow n ^ 2 ≤ 2 * (gauge n:ℝ) := by
  filter_upwards [slow_top.eventually (eventually_ge_atTop 2)] with n h
  have hx : slow n ^ 2 < (gauge n:ℝ)+1 := Nat.lt_floor_add_one _
  nlinarith

theorem gauge_floor (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * slow n ≤ (gauge n:ℝ) := by
  filter_upwards [gauge_cover,slow_top.eventually (eventually_ge_atTop (2*K))] with n hh hx
  have hl : 0 ≤ slow n := by unfold slow; positivity
  nlinarith only [hh,mul_le_mul_of_nonneg_right hx hl]

theorem log_below (j : ℕ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * Real.log n ^ j ≤ (gauge n:ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ)
    (by norm_num : (0:ℝ)<1/8192)).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := K)).mul ho).eventually (gt_mem_nhds (by simp : K*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ),gauge_floor 1] with n h hn hg
  change K*((Real.log n)^(j:ℝ)/(n:ℝ)^(1/8192:ℝ))<1 at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_natCast,← mul_div_assoc,div_lt_one (by positivity)] at h
  rw [one_mul] at hg
  exact h.le.trans hg

theorem root_small (n : ℕ) : (gauge n:ℝ)^1024 ≤ Real.sqrt (Real.sqrt n) := by
  have hu : (gauge n:ℝ) ≤ slow n ^ 2 := Nat.floor_le (sq_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hu 1024).trans (le_of_eq ?_)
  rw [← pow_mul,slow,← Real.rpow_natCast ((n:ℝ)^(1/8192:ℝ)) (2*1024),
    ← Real.rpow_mul (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem eventually_restricted :
    ∀ᶠ n : ℕ in atTop, Restrict n (gauge n) := by
  obtain ⟨C,hC,hc⟩ := LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
    (by norm_num : (0:ℝ)<1/16384)
  have ht : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
  filter_upwards [eventually_ge_atTop (1:ℕ),log_below 0 1,log_below 2 4,ht.eventually prices,
    gauge_floor C] with n hn hh hl hp hq
  simp only [pow_zero,one_mul] at hh
  refine ⟨hn,hh,?_,hp,?_⟩
  · rw [Nat.cast_pow,Real.log_pow]; push_cast; linarith only [hl]
  intro m hm hb
  refine (hc m hm).trans (le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hb) (by norm_num : (0:ℝ)≤1/16384))
    hC.le) ?_)
  rw [Nat.cast_pow,← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_mul (by positivity),
    show (↑(2:ℕ):ℝ)*(1/16384)=1/8192 by norm_num]
  exact hq

#print axioms gauge_cover
#print axioms log_below
#print axioms root_small
#print axioms eventually_restricted

end ZwsAudit.Zero
end
