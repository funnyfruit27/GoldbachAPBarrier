import ZwsCheckCapEuler

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def sieve (U : Finset ℕ) (n : ℕ) := U \ n.primeFactors

def closeProduct (U : Finset ℕ) (ε : ℝ) : Prop :=
  (∏ p ∈ U, twin p) ≤ (1+ε) * ∏' p : ℕ, twin p

theorem select_primes (he : 0 < ε) : ∃ U : Finset ℕ, primes U ∧ closeProduct U ε := by
  have ht : 0 < ∏' p : ℕ, twin p := by
    have h := sigma_ge (n:=2) le_rfl (by norm_num)
    rw [sigma,Nat.prime_two.primeFactors] at h
    rw [show ({2}:Finset ℕ).filter (fun p => 2 < p) = ∅ by decide,prod_empty,mul_one] at h
    linarith
  have hu : (∏' p : ℕ,twin p) < (1+ε) * ∏' p : ℕ, twin p := by
    linarith only [mul_pos he ht]
  obtain ⟨Q,hQ⟩ := (twin_converges.hasProd.eventually (gt_mem_nhds hu)).exists
  refine ⟨(Q:Finset ℕ).filter Nat.Prime,fun _ h => (mem_filter.mp h).2,?_⟩
  unfold closeProduct
  refine le_trans (le_of_eq ?_) (le_of_lt hQ)
  refine prod_subset (filter_subset _ _) fun p hp h => ?_
  have hh : ¬p.Prime := fun h1 => h (mem_filter.mpr ⟨hp,h1⟩)
  simp [twin,hh]

theorem pre_subset (U : Finset ℕ) (n : ℕ) : sieve U n ⊆ U := sdiff_subset

theorem pre_safe (hu : primes U) (hn : 0 < n) : survives (sieve U n) n := by
  intro p hp hd
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
  exact h2 ((hu _ h1).mem_primeFactors hd hn.ne')

theorem pre_product (hu : primes U) (hn : 0 < n) (ev : Even n)
    (hc : closeProduct U ε) :
    scale n * (Sieve.density (localMass n) (sieve U n) * scale (modulus (sieve U n))) ≤
      (1+ε) * sigma n := by
  have hd : Disjoint n.primeFactors (sieve U n) :=
    disjoint_left.mpr fun _ h i => (Finset.mem_sdiff.mp i).2 h
  have hs : U ⊆ n.primeFactors ∪ sieve U n := by
    intro p hp
    by_cases h : p ∈ n.primeFactors
    · exact mem_union_left _ h
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  rw [scale_even hn ev,presift_factor (hu.mono (pre_subset _ _)) (pre_safe hu hn) ev,
    mul_assoc,← prod_union hd,sigma]
  have h := (prod_le_prod_of_subset_of_le_one₀ hs
    (fun p _ => (twin_bounds p).1) (fun p _ _ => (twin_bounds p).2)).trans hc
  have he := mul_le_mul_of_nonneg_left h (Hinge.factor_nonneg n)
  unfold Hinge.localFactor at *
  linarith only [he]

#print axioms select_primes
#print axioms pre_product

end ZwsAudit.Cap
end
