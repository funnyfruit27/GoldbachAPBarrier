import ZwsCheckPositiveParameters
import ZwsCheckSieveCeiling

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def pool (n : ℕ) := Sieve.head (small n)
def massV (n : ℕ) := Sieve.density (localMass n) (pool n)

theorem small_limit : Tendsto (fun n : ℕ => (small n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [log_below 0 b,eventually_restricted] with n h hh
  rw [pow_zero,mul_one] at h
  rw [small,power,Nat.cast_pow]
  exact h.trans (le_self_pow₀ hh.large (by decide : 8 ≠ 0))

theorem pool_spec (n : ℕ) (p : ℕ) (h : p ∈ pool n) : p ≤ small n ∧ Nat.Prime p := by
  obtain ⟨hp,hq⟩ := (mem_head (Nat.cast_nonneg (α:=ℝ) (small n))).mp h
  exact ⟨by exact_mod_cast hp,hq⟩

theorem budget40 : budget 40 ≤ 1/100000000 := by
  have he : Real.exp 32 ≤ (3:ℝ)^32 := by
    rw [show (32:ℝ) = (↑(32:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  unfold budget
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num at he ⊢
  linarith

theorem depth_eq (h : 1 ≤ gauge n) : level (Real.log (small n)) 40 = (depthCut n:ℝ) := by
  have hv : (0:ℝ) < gauge n := by exact_mod_cast h
  unfold level small depthCut power
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,
    show (↑(8:ℕ):ℝ) * Real.log (gauge n) * (4 * (↑(40:ℕ):ℝ) + 6) =
      (↑(1328:ℕ):ℝ)*Real.log (gauge n) by norm_num; ring,
    Real.exp_nat_mul,Real.exp_log hv]

theorem log_small :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ 1024 * Real.log (small n) := by
  filter_upwards [gauge_cover,log_below 0 2,eventually_ge_atTop 1] with n hh hh' hn
  rw [pow_zero,mul_one] at hh'
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hg : (0:ℝ) < gauge n := by linarith
  have he : slow n ^ 2 ≤ (gauge n:ℝ)^2 := hh.trans (by nlinarith)
  have ht := Real.log_le_log (by unfold slow; positivity) he
  rw [Real.log_pow,slow,Real.log_rpow hx,Real.log_pow] at ht
  rw [small,power,Nat.cast_pow,Real.log_pow]
  norm_num at ht ⊢
  linarith

theorem density_cap :
    ∀ᶠ n : ℕ in atTop, Even n → Real.log n * massV n ≤ 2048 * sigma n := by
  have hm := (mertens_third_theorem_tendsto.comp small_limit).eventually
    (gt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) < 1 from
      Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])))
  filter_upwards [log_small,hm,eventually_gt_atTop 0] with n hl ht hn
  intro ev
  change Real.log (small n) * base (pool n) < 1 at ht
  have hp := fun p h => (pool_spec n p h).2
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos n
  have hb := base_nonnegative hp
  refine (mul_le_mul_of_nonneg_left (density_ceiling hn ev hp)
    (Real.log_natCast_nonneg n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ht.le hs.le,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hb hs.le)]

#print axioms budget40
#print axioms depth_eq
#print axioms density_cap

end ZwsAudit.Positive
end
