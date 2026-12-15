import ZwsCheckPositiveGuard
import ZwsCheckPositiveBand

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S : Finset ℕ}

theorem band_budget :
    ∀ᶠ n : ℕ in atTop, ∀ (t : ℕ) (S : Finset ℕ), S ⊆ slopes n → S ⊆ band t →
      Real.log n * (S.card:ℝ) ≤ 530000 * t := by
  filter_upwards [height_top.eventually (eventually_gt_atTop 0),gate_cost,
    eventually_restricted,log_below 1 1] with n hx hb hz hl
  rw [one_mul,pow_one] at hl
  intro t S hs ht
  rcases S.eq_empty_or_nonempty with h|⟨r,hr⟩
  · rw [h,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hv : 1 ≤ gauge n := by exact_mod_cast hz.large
  have hp : S ⊆ cleanBand (gate n) t := fun p hp =>
    mem_filter.mpr ⟨ht hp,fun _ he => (slope_info (hs hp)).2.2 _ (gate_sub hv he)⟩
  have hh := (Nat.cast_le.mpr (card_le_card hp)).trans (band_upper hx (fun _ h => gate_height h) t)
  have hg := gate_level hz hl
  have he : (small n:ℝ) ≤ 2*t := by
    exact_mod_cast (slope_far (hs hr)).le.trans (mem_Ioc.mp (ht hr)).2
  linarith only [mul_le_mul_of_nonneg_left hh (Real.log_natCast_nonneg n),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg t),hg,he,Nat.cast_nonneg (α:=ℝ) t]

theorem harm_in (ht : 1 ≤ k) (hs : S ⊆ band k) :
    k * harm S ≤ (S.card:ℝ) := by
  rw [harm,mul_sum]
  suffices (∑ r ∈ S, k * (r:ℝ)⁻¹) ≤ ∑ _r ∈ S, (1:ℝ) by simpa using this
  refine sum_le_sum fun r hr => ?_
  have hk := (mem_Ioc.mp (hs hr)).1
  rw [← div_eq_mul_inv,div_le_one (by exact_mod_cast (by omega : 0 < r) : (0:ℝ) < r)]
  exact Nat.cast_le.mpr hk.le

theorem band_harm :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → ∀ (S : Finset ℕ), S ⊆ slopes n → S ⊆ band t →
      Real.log n * harm S ≤ 530000 := by
  filter_upwards [band_budget] with n h
  intro t ht S hs hS
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  apply le_of_mul_le_mul_right _ hp
  linarith only [h t S hs hS,mul_le_mul_of_nonneg_left (harm_in ht hS) (Real.log_natCast_nonneg n)]

#print axioms band_budget
#print axioms band_harm

end ZwsAudit.Positive
end
