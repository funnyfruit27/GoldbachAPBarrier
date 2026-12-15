import ZwsCheckCapThree
import ZwsCheckRepeatShort

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def floorCut (n : ℕ) (α : ℝ) := Cap.level n (α+1/4)

theorem near_root (hn : 1 ≤ n) (hx : x ≤ 1/2) (hr : r ∈ factorsAt n t x) :
    (r:ℝ) ≤ Real.sqrt n := by
  rw [Real.sqrt_eq_rpow]
  exact (in_factors.mp hr).2.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx)

theorem root_low (hr : (r:ℝ) ≤ Real.sqrt n) (hr' : 1 ≤ r) :
    Cap.level n (1/2) ≤ n/r := by
  have hh : (Cap.level n (1/2):ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Nat.floor_le (by positivity)
  have h : (Cap.level n (1/2):ℝ)*r ≤ n :=
    (mul_le_mul hh hr (by positivity) (by positivity)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg n))
  exact (Nat.le_div_iff_mul_le hr').mpr (by exact_mod_cast h)

theorem r_log (hx : x ≤ 1/2) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ factorsAt n t x, 1 ≤ Real.log (n/r:ℕ) := by
  filter_upwards [(logNatTop.comp (large_level (show (0:ℝ)<1/2 by norm_num))).eventually
    (eventually_ge_atTop 1), (large_level (show (0:ℝ)<1/2 by norm_num)).eventually
    (eventually_ge_atTop 1),eventually_ge_atTop 1] with n hl hu hn r hr
  have h1 := root_low (near_root hn hx hr) (in_factors.mp hr).1.pos
  exact le_trans hl (Real.log_le_log (by exact_mod_cast hu : (0:ℝ)<Cap.level n (1/2)) (Nat.cast_le.mpr h1))

theorem fits (ha : α < 1/4) (Q : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q*(Cap.level n α * Cap.level n α) ≤ floorCut n α := by
  filter_upwards [powers_enough (by linarith : 0 < 1/4-α) Q,eventually_ge_atTop 1] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (Cap.level n α:ℝ) ≤ (n:ℝ)^α := Nat.floor_le (by positivity)
  apply Nat.le_floor
  push_cast
  refine (mul_le_mul h (mul_le_mul hh hh (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hn',← Real.rpow_add hn',show 1/4-α+(α+α)=α+1/4 by ring]

theorem width_regular (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Window n (n/2) (5*n/8) → ∀ {r : ℕ}, 1 ≤ r →
      (r:ℝ) ≤ Real.sqrt n → ∀ u : ℕ,
        width n (n/2) (5*n/8) u r * r ≤ (1+ε)*expected (n/2) (5*n/8) := by
  filter_upwards [powers_enough (by norm_num : (0:ℝ)<1/2) (9/ε),eventually_ge_atTop 72]
    with n h hn hw r hr hs u
  have h1 := Repeat.width_add hw hr u
  have h2 : width n (n/2) (5*n/8) u r * r ≤ expected (n/2) (5*n/8) + r := by
    rw [width,expected,← Nat.cast_sub hw.sorted]
    exact_mod_cast h1
  rw [← Real.sqrt_eq_rpow,div_le_iff₀ he] at h
  have ht := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg n)
  rw [mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg n)] at ht
  linarith only [ht,hs,h2,mul_le_mul_of_nonneg_right (mid_width hn) he.le]

#print axioms r_log
#print axioms fits
#print axioms width_regular

end ZwsAudit.Flip
end
