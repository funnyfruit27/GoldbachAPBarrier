import ZwsCheckCapDenominator
import ZwsCheckCapPowers

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def budget (n a b : ℕ) (ε y : ℝ) :=
  expected a b * sigma n * (1+ε)^3 / (y * Real.log n)

def remCost (n : ℕ) (U : Finset ℕ) (y K : ℝ) :=
  errors n (level n y) U (K*apErr n)

theorem main_budget (hw : Window n a b) (ev : Even n) (hy : 0 < y)
    (he : 0 < ε) (hc : scale r ≤ 1+ε) :
    expected a b * sigma n * (1+ε) * scale r^2 / (y * Real.log n * r) ≤
      budget n a b ε y / r := by
  have h1 := (expected_range hw).1
  have h2 := zero_le_one.trans (sigma_ge (by have := hw.large;omega) ev)
  have hl : 0 < Real.log n := by linarith only [hw.high]
  rw [budget,div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show (1+ε)^3 = (1+ε)*(1+ε)^2 by ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_nn r) hc 2) (by positivity)

theorem admit_rows (ht : 0 < t) (hy : 0 < y) (hx : x+2*y < 1) (hu : primes U)
    (hK : 0 ≤ K) (h : ∀ {n a b : ℕ}, Window n a b → GoodRows n a b (K*apErr n)) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
    ∀ r ∈ factorsAt n t x, Admits n a b r (level n y) (sieve U n) (K*apErr n) ∧
      ∀ q ∈ sieve U n, q ≤ level n y := by
  filter_upwards [prices,modulus_room hx (modulus U),powers_enough ht (modulus U),
    (large_level hy).eventually (eventually_ge_atTop (modulus U))] with n hpr h1 h2 h3 ev a b hw r hr
  obtain ⟨hp,ha,hb,_⟩ := in_factors.mp hr
  have h4 : modulus U < r := by exact_mod_cast (h2.trans_lt ha)
  have h5 := beyond_level hu h4 hp
  have hs := pre_subset U n
  have hz := (mod_pos hu).trans_le h3
  have hm : r * (modulus (sieve U n) * (level n y * level n y)) ≤ a :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (modulus_mono hu hs))) (h1 hw r hb)
  exact ⟨⟨hw,ev,h hw,hpr,by unfold apErr;positivity,hp.pos,hz,hu.mono hs,
    fun q hq => (h5 q (hs hq)).2,hm⟩,fun q hq => (h5 q (hs hq)).1.trans h3⟩

theorem all_rows (g : Global) (ht : 0 < t) (hy : 0 < y) (hx : x+2*y < 1) (he : 0 < ε) :
    ∃ (U : Finset ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ {a b : ℕ}, Window n a b → ∀ r ∈ factorsAt n t x,
        row n a b r (level n y) ≤ budget n a b ε y / r + remCost n U y K := by
  obtain ⟨K,hK,h⟩ := rows g
  obtain ⟨U,hu,hc⟩ := select_primes he
  refine ⟨U,K,hK,?_⟩
  filter_upwards [admit_rows ht hy hx hu hK.le h,scale_at_large he ht x] with n hn hs ev a b hw r hr
  obtain ⟨hA,hq⟩ := hn ev hw r hr
  obtain ⟨hp,_,_,hd⟩ := in_factors.mp hr
  have ht' := product_pre hu (by have := hw.large;omega : 0 < n) ev hc hd hA.pre
  refine (upper_sieve hA hq).trans (add_le_add
    ((scaled_cap hA hd rfl hy hp ht').trans (main_budget hw ev hy he (hs r hr))) ?_)
  rw [remCost,errors,errors,expense,expense]
  have h0 := hA.cost
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (card_le_card (pre_subset U n))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) h0) (sq_nonneg _)

#print axioms all_rows

end ZwsAudit.Cap
end
