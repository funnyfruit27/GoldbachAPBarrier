import ZwsCheckBoxCost
import ZwsCheckBoxRank

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi : ι → ℕ}

theorem cost (hK : 0 ≤ K) (hK' : K ≤ Real.log n)
    (U : Finset ℕ) (hs : Fits n lo hi) (hf : Tall n j lo)
    (hx : 1 ≤ Real.log n) (hn : 1 ≤ n)
    (hb : 0 < β) (hj : 1 ≤ (j:ℝ) * β) (t : ℝ) :
    Cap.errors n (Cap.level n t) (sieve U n) (loss n K ι) * Real.log n ≤
      (2^U.card * Real.log n^3) * (n:ℝ)^(2*t+(1/2+β)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  have hz : (Cap.level n t:ℝ) ≤ (n:ℝ)^t := Nat.floor_le (by positivity)
  have hc := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card (pre_subset U n))
  have h1 := mul_le_mul_of_nonneg_left (all_factors hs hf hx hK hK' hb hj) (Real.sqrt_nonneg (n:ℝ))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log n))) h1
    (by positivity) (by positivity)
  have h3 := mul_le_mul (pow_le_pow_left₀ (by positivity) hz 2) h2 (by positivity) (by positivity)
  rw [Real.rpow_add hp,two_mul t,Real.rpow_add hp,Real.rpow_add hp,← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_right h3 hl).trans_eq (by ring)

theorem negligible (U : Finset ℕ) (ht : 2*t+(1/2+β) < 1-δ) :
    ∀ᶠ n : ℕ in atTop, (2^U.card * Real.log n^3) * (n:ℝ)^(2*t+(1/2+β)) ≤ (n:ℝ)^(1-δ) := by
  filter_upwards [Hinge.slow (2^U.card) 3 (sub_pos.mpr ht),eventually_ge_atTop 1] with n hh hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^(2*t+(1/2+β)))
  rwa [← Real.rpow_add hp,sub_add_cancel] at he

#print axioms cost
#print axioms negligible

end ZwsAudit.Box
end
