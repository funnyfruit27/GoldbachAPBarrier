import ZwsCheckZeroTransfer

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

/- Specialization of ZwsCheckEuler to the minimal platform dependency chain. -/
def oddDiv (n : ℕ) := n.primeFactors.filter (2 < ·)
def raiseFactor (n p : ℕ) : ℝ :=
  if p ∈ oddDiv n then ((p:ℝ)-1)/((p:ℝ)-2) else 1
def extended (n p : ℕ) : ℝ :=
  (if p = 2 then 2 else 1) * twin p * raiseFactor n p

theorem adjustment (n : ℕ) :
    HasProd (raiseFactor n) (∏ p ∈ oddDiv n, ((p:ℝ)-1)/((p:ℝ)-2)) := by
  have w : HasProd (raiseFactor n) (∏ p ∈ oddDiv n, raiseFactor n p) :=
    hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
  rwa [show (∏ p ∈ oddDiv n, ((p:ℝ)-1)/((p:ℝ)-2)) =
      (∏ p ∈ oddDiv n, raiseFactor n p) from
    prod_congr rfl (fun p hp => (ite_eq_left hp).symm)]

theorem extended_product (n : ℕ) :
    HasProd (fun p : Nat.Primes => extended n p) (sigma n) := by
  have a : HasProd (extended n) (sigma n) :=
    ((hasProd_ite_eq 2 (2:ℝ)).mul twin_converges.hasProd).mul (adjustment n)
  have b : Function.mulSupport (extended n) ⊆ {i : ℕ | i.Prime} := by
    intro p hp
    by_contra h
    change ¬ p.Prime at h
    have d : p ≠ 2 := by rintro rfl;exact h Nat.prime_two
    have t : p ∉ oddDiv n := fun h₀ =>
      h (Nat.prime_of_mem_primeFactors (mem_filter.mp h₀).1)
    exact hp (by simp [extended,twin,raiseFactor,h,t,d])
  exact (hasProd_subtype_iff_of_mulSupport_subset b).mpr a

theorem term_match (hn : 1 ≤ n) (ev : Even n) (hp : p.Prime) :
    1 + singularTermBinary p n = extended n p := by
  rw [singularTermBinary_prime hp]
  by_cases w : p=2
  · subst p
    have v := even_iff_two_dvd.mp ev
    norm_num [extended,raiseFactor,oddDiv,twin,v]
  have e : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm w)
  have f : p ∈ oddDiv n ↔ p ∣ n := by
    simp [oddDiv,Nat.mem_primeFactors,hp,e,show n≠0 by omega]
  by_cases a : p ∣ n
  · have a₁ : 2 < (p:ℝ) := by exact_mod_cast e
    have t₁ : 0 < (p:ℝ)-2 := by linarith
    have t₂ : 0 < (p:ℝ)-1 := by linarith
    simp only [extended,twin,raiseFactor,a,hp,e,f,w,ite_false,ite_true,and_self,one_mul]
    field_simp
    ring
  · simp [extended,raiseFactor,f,a,twin,hp,e,w,sub_eq_add_neg]

theorem binary_sigma (hn : 1 ≤ n) (ev : Even n) :
    goldbachBinarySingularSeries n = sigma n := by
  have eq : (fun p : Nat.Primes => 1 + singularTermBinary p n) =
      (fun p : Nat.Primes => extended n p) := funext fun p => term_match hn ev p.2
  rw [(goldbachBinarySingularSeries_eq_tprod hn).2,eq,
    (extended_product n).tprod_eq]

#print axioms binary_sigma

end ZwsAudit.Zero
end
