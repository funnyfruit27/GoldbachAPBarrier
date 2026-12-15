import ZwsCheckPositiveForcing

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def exceptional (n : ℕ) :=
  (slopes n).filter fun r => (1+1/4096)*predicted n r < actualRow n r

theorem slope_info (hr : r ∈ slopes n) :
    1 < r ∧ r ≤ n / long n ∧ survives (pool n) r := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  obtain ⟨h3,h4⟩ := mem_erase.mp h1
  obtain ⟨h5,h6⟩ := mem_Icc.mp h4
  exact ⟨by omega,h6,h2⟩

theorem slope_far (hr : r ∈ slopes n) : small n < r := by
  obtain ⟨h1,-,h3⟩ := slope_info hr
  by_contra! hc
  have h := Nat.minFac_prime h1.ne'
  have he : r.minFac ∈ pool n :=
    (mem_head (Nat.cast_nonneg _)).mpr
      ⟨Nat.cast_le.mpr ((Nat.minFac_le (by omega : 0 < r)).trans hc),h⟩
  exact h3 _ he (Nat.minFac_dvd r)

theorem supply (hn : 72 ≤ n) (ev : Even n) (hg : (19997/20000)*bench n ≤ gainOff n)
    (ht : actualOff n ≤ 2050 * bench n) :
    (49/100)*bench n < ∑ r ∈ exceptional n, actualRow n r := by
  have he : gainOff n ≤
      (∑ r ∈ exceptional n, actualRow n r) + (1/4096)*actualOff n := by
    rw [gainOff,exceptional,sum_filter,actualOff,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    have hr' : 1 ≤ r := (slope_info hr).1.le
    have hp : 0 ≤ predicted n r := ideal_nn (by omega) ev hr' _ _ _
    have ha : 0 ≤ actualRow n r := link_nn _ _ _ _ _
    split <;> linarith
  linarith only [he,hg,ht,bench_positive hn ev]

theorem positive_mass (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      (49/100)*bench n < ∑ r ∈ exceptional n, actualRow n r := by
  filter_upwards [forcing g,eventually_ge_atTop 72] with n h hn
  intro ev hc
  exact supply hn ev (h ev hc).1 (h ev hc).2

#print axioms slope_far
#print axioms supply
#print axioms positive_mass

end ZwsAudit.Positive
end
