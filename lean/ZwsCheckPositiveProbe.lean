import ZwsCheckPositiveLocal
import ZwsCheckPositiveMany

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem gauge_limit : Tendsto (fun n : ℕ => (gauge n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [log_below 0 b] with n h
  simpa only [pow_zero,mul_one] using h

theorem probe_small (hv : 1 ≤ gauge n) : probes n ⊆ pool n := by
  intro p hp
  obtain ⟨hu,hq⟩ := (mem_head (Nat.cast_nonneg (α:=ℝ) (gauge n))).mp hp
  exact (mem_head (Nat.cast_nonneg _)).mpr ⟨hu.trans (Nat.cast_le.mpr
    (le_self_pow₀ hv (by decide : 8 ≠ 0))),hq⟩

theorem probe_bound :
    ∀ᶠ n : ℕ in atTop, Real.log n * base (probes n) ≤ 8192 := by
  have hm := (mertens_third_theorem_tendsto.comp gauge_limit).eventually
    (gt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) < 1 from
      Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])))
  filter_upwards [log_small,hm] with n hl ht
  change Real.log (gauge n) * base (probes n) < 1 at ht
  rw [small,power,Nat.cast_pow,Real.log_pow] at hl
  norm_num at hl
  have hb := base_nonnegative (P:=probes n) fun p h => (Nat.mem_primesLE.mp h).2
  linarith only [mul_le_mul_of_nonneg_right hl hb,ht]

theorem probe_level (hv : 1 ≤ gauge n) :
    level (Real.log (gauge n)) 40 = (gauge n:ℝ)^166 := by
  have hv' : (0:ℝ) < gauge n := by exact_mod_cast hv
  rw [level,show Real.log (gauge n) * (4 * (↑(40:ℕ):ℝ) + 6) =
      (↑(166:ℕ):ℝ)*Real.log (gauge n) by norm_num; ring,
    Real.exp_nat_mul,Real.exp_log hv']

theorem level_loss (hz : Restrict n (gauge n)) (hl : Real.log n ≤ gauge n)
    (hr : r ∈ slopes n) :
    Real.log n ^ 2 * level (Real.log (gauge n)) 40 ^ 2 ≤ (n:ℝ)/r := by
  obtain ⟨hr',hr'',-⟩ := slope_info hr
  have hv : 1 ≤ gauge n := by exact_mod_cast hz.large
  have ha : 1 ≤ long n := one_le_pow₀ hv
  have hd := (Nat.le_div_iff_mul_le ha).mp hr''
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h1 : (long n:ℝ) ≤ (n:ℝ)/r := (le_div_iff₀ hr0).mpr (by
    rw [mul_comm]; exact_mod_cast hd)
  refine le_trans ?_ h1
  rw [probe_level hv,long,power,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2)
    (sq_nonneg _)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hz.large (by decide : 2+166*2 ≤ 512)

#print axioms probe_bound
#print axioms level_loss

end ZwsAudit.Positive
end
