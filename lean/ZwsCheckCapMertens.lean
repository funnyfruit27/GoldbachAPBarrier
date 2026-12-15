import ZwsCheckCapPowers
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def primesTo (Z : ℕ) := (Icc 2 Z).filter Nat.Prime

theorem row_subset (n : ℕ) (t x : ℝ) :
    factorsAt n t x ⊆ primesTo (level n x) \ primesTo (level n t) := by
  intro r h
  refine Finset.mem_sdiff.mpr ⟨(mem_filter.mp h).1,?_⟩
  intro h'
  exact (in_factors.mp h).2.1.not_ge
    ((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp h').1).2)

theorem log_cap (hn : 1 < n) (ht : 1 ≤ level n t) :
    Real.log (level n t) ≤ t*Real.log n ∧ t * Real.log n ≤ Real.log (level n t) + Real.log 2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht' : 1 ≤ (level n t:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (level n t:ℝ) := by linarith
  rw [← Real.log_rpow hn',← Real.log_mul ht0.ne' (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨Real.log_le_log ht0 (Nat.floor_le (by positivity)),Real.log_le_log (by positivity) ?_⟩
  have h : (n:ℝ)^t < (level n t:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem mertens_multipliers (ht : 0 < t) (hx : t ≤ x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
    ∑ r ∈ factorsAt n t x, Real.log r / (r:ℝ) ≤ (x-t+ε)*Real.log n := by
  obtain ⟨_,_,C,_,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  filter_upwards [(large_level ht).eventually (eventually_ge_atTop 3),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop ((2*C+Real.log 2)/ε))] with n h1 hn h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h3 : level n t ≤ level n x := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hx)
  have ht' := h1.trans h3
  have hs : primesTo (level n t) ⊆ primesTo (level n x) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl h3)
  have h0 (d : ℕ) (hd : 3 ≤ d) : |(∑ p ∈ primesTo d, Real.log p / (p:ℝ)) - Real.log d| ≤ C := by
    refine le_trans (le_of_eq ?_) (h d hd).1
    congr 3
    ext i
    simp only [primesTo,mem_filter]
  have hw := (abs_le.mp (h0 _ ht')).2
  have hv := (abs_le.mp (h0 _ h1)).1
  have hp := (log_cap hn (by omega : 1 ≤ level n t)).2
  have hq := (log_cap hn (by omega : 1 ≤ level n x)).1
  have hh := (div_le_iff₀ he).mp h2
  refine (sum_le_sum_of_subset_of_nonneg (row_subset n t x) ?_).trans ?_
  swap
  · rw [sum_sdiff_eq_sub hs]
    linarith only [hw,hv,hp,hq,hh]
  intro r hr _
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_filter.mp
    (Finset.mem_sdiff.mp hr).1).2.pos)) (Nat.cast_nonneg _)

#print axioms mertens_multipliers

end ZwsAudit.Cap
end
