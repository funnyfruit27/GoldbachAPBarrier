import ZwsCheckCapCover
import ZwsCheckCapEstimate

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem scale_mul (hc : n.Coprime r) : scale (n*r) = scale n * scale r := by
  rw [scale,scale,scale,hc.primeFactors_mul,prod_union hc.disjoint_primeFactors]

theorem scale_single (hp : p.Prime) : scale p = 1 + ((p:ℝ)-1)⁻¹ := by
  rw [scale,hp.primeFactors,prod_singleton]

theorem scale_nn (M : ℕ) : 0 ≤ scale M := by
  apply prod_nonneg
  intro p hp
  exact add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr
    (by exact_mod_cast Nat.pos_of_mem_primeFactors hp)))

theorem prime_ratio (hp : p.Prime) (ht : 2 < p) :
    1+((p:ℝ)-1)⁻¹ = ((p:ℝ)-1)/((p:ℝ)-2) * twin p := by
  rw [twin,ite_eq_left (show p.Prime ∧ 2 < p from ⟨hp,ht⟩)]
  have h : (2:ℝ) < p := by exact_mod_cast ht
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

theorem scale_even (hn : 0 < n) (ev : Even n) :
    scale n = 2 * Hinge.localFactor n * ∏ p ∈ n.primeFactors, twin p := by
  have h2 := Nat.prime_two.mem_primeFactors (even_iff_two_dvd.mp ev) hn.ne'
  have hh : n.primeFactors.filter (fun p => 2 < p) = n.primeFactors.erase 2 := by
    ext p
    rw [mem_filter,mem_erase]
    have h : p ∈ n.primeFactors → 2 ≤ p := fun h => (Nat.prime_of_mem_primeFactors h).two_le
    constructor
    · exact fun h => ⟨h.2.ne',h.1⟩
    · exact fun hh => ⟨hh.2,lt_of_le_of_ne (h hh.2) hh.1.symm⟩
  have he : (∏ p ∈ n.primeFactors.erase 2, (1+((p:ℝ)-1)⁻¹)) =
      (∏ p ∈ n.primeFactors.erase 2, ((p:ℝ)-1)/((p:ℝ)-2)) *
        ∏ p ∈ n.primeFactors.erase 2, twin p := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [← hh,mem_filter] at hp
    exact prime_ratio (Nat.prime_of_mem_primeFactors hp.1) hp.2
  rw [scale,Hinge.localFactor,hh,← mul_prod_erase _ (fun p : ℕ => 1+((p:ℝ)-1)⁻¹) h2,
    ← mul_prod_erase _ twin h2,he,show twin 2 = 1 by norm_num [twin]]
  norm_num
  ring

theorem presift_factor (hp : primes W) (hw : survives W n) (ev : Even n) :
    Sieve.density (localMass n) W * scale (modulus W) = ∏ p ∈ W, twin p := by
  rw [Sieve.density,scale,show (modulus W).primeFactors = W from Nat.primeFactors_prod hp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p h => ?_
  have hn : p ≠ 2 := fun he => hw p h (he.symm ▸ even_iff_two_dvd.mp ev)
  have h2 : 2 < p := by have := (hp _ h).two_le; omega
  rw [mass_prime n (hp _ h),ite_eq_right (hw p h),twin,ite_eq_left ⟨hp _ h,h2⟩,one_div,
    ← inv_pow]
  ring

#print axioms scale_even
#print axioms presift_factor

end ZwsAudit.Cap
end
