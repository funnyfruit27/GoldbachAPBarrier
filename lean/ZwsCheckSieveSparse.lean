import ZwsCheckSieveCensus
import ZwsCheckSieveCompare

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {v : ℝ} {P : Finset ℕ}

theorem prime_relative (hv : v < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b → LongEnough n a b v →
    ∀ P ⊆ head (Real.log n), ((genuine n a b).card:ℝ) ≤ ε * model n a b P := by
  obtain ⟨D,hD,h⟩ := high_density (ε/8) (by positivity)
  obtain ⟨K,hK,h'⟩ := high_count hD
  filter_upwards [h,h',main_sigma hv (by positivity : 0 < ε/(2*K))] with n h0 h1 h2
  intro he a b hw hl P hp
  have hu := h0 he P hp
  have hv' := h1 he hw
  have hs := h2 he hw.1 hl P hp
  have hlow : model n a b (highSet n D) ≤ ε/8 * model n a b P := by
    unfold model
    rw [mul_left_comm (ε/8)]
    exact mul_le_mul_of_nonneg_left hu (main_nonneg hw.1)
  have hsmall : K * (sigma n * n / Real.log n ^ 2) ≤ ε/2 * model n a b P := by
    refine (mul_le_mul_of_nonneg_left hs hK.le).trans ?_
    exact le_of_eq (by field_simp)
  linarith only [hsmall,hv',hlow]

theorem primes_sub (n a b : ℕ) (P : Finset ℕ) : primeSide n a b P ⊆ genuine n a b := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).1,h2⟩

theorem negligible_primes (hv : v < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ {a b : ℕ}, Upper n a b → LongEnough n a b v →
      ∀ P ⊆ head (Real.log n), ((primeSide n a b P).card : ℝ) ≤ ε * model n a b P := by
  filter_upwards [prime_relative hv hε] with n h
  intro he a b hw hl P hp
  exact (Nat.cast_le.mpr (card_le_card (primes_sub _ _ _ P))).trans (h he hw hl P hp)

#print axioms prime_relative
#print axioms negligible_primes

end ZwsAudit.Sieve
end
