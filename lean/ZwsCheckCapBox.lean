import ZwsCheckHingeTriples
import ZwsCheckBalanceReciprocal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def primes (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p

theorem primes.mono (h : primes S) (ht : T ⊆ S) : primes T :=
  fun p hp => h p (ht hp)

theorem primes.join (h : primes S) (ht : primes T) : primes (S ∪ T) :=
  fun p hp => (mem_union.mp hp).elim (h p) (ht p)

theorem primes.coprime (h : primes S) (hc : survives S r) : r.Coprime (modulus S) :=
  Nat.Coprime.prod_right fun p hp => ((h p hp).coprime_iff_not_dvd.mpr (hc p hp)).symm

theorem modulus_mono (hp : primes S) (ht : T ⊆ S) : modulus T ≤ modulus S :=
  Nat.le_of_dvd (mod_pos hp) (prod_dvd_prod_of_subset _ _ _ ht)

theorem modulus_join (hp : primes T) (S : Finset ℕ) :
    modulus (S ∪ T) ≤ modulus S * modulus T := by
  have he : modulus (S ∪ T) = modulus S * modulus (T \ S) := by
    unfold modulus
    rw [← prod_union (show Disjoint S (T \ S) from disjoint_left.mpr fun _ h i => (mem_sdiff.mp i).2 h)]
    rw [union_sdiff_self_eq_union]
  rw [he]
  exact Nat.mul_le_mul_left _ (modulus_mono hp sdiff_subset)

def basis (M Z : ℕ) :=
  ((Icc 1 Z).powerset).filter fun S => primes S ∧ survives S M ∧ modulus S ≤ Z

theorem basis_iff :
    S ∈ basis M Z ↔ primes S ∧ survives S M ∧ modulus S ≤ Z := by
  rw [basis,mem_filter,mem_powerset]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro p hp
  have hd : p ∣ modulus S := dvd_prod_of_mem (fun i => i) hp
  exact mem_Icc.mpr ⟨(h.1 p hp).pos,(Nat.le_of_dvd (mod_pos h.1) hd).trans h.2.2⟩

theorem basis_size (M Z : ℕ) : (basis M Z).card ≤ Z := by
  have he : (Icc 1 Z).card = Z := by simp
  refine le_trans ?_ he.le
  refine card_le_card_of_injOn modulus ?_ ?_
  · intro S hS
    obtain ⟨hp,_,he⟩ := basis_iff.mp hS
    exact mem_Icc.mpr ⟨mod_pos hp,he⟩
  exact fun _ hS _ hT he => mod_inj (basis_iff.mp hS).1 (basis_iff.mp hT).1 he

def poolSum (M Z : ℕ) :=
  ∑ S ∈ basis M Z, ∏ p ∈ S, ((p:ℝ)-1)⁻¹

theorem pool_pos (M : ℕ) (hZ : 1 ≤ Z) : 1 ≤ poolSum M Z := by
  have he : (∅:Finset ℕ) ∈ basis M Z := by
    rw [basis_iff]
    simp [primes,survives,modulus,hZ]
  have h := single_le_sum (f:=fun S : Finset ℕ => ∏ p ∈ S, ((p:ℝ)-1)⁻¹)
    (fun S hS => prod_nonneg (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr
      (by exact_mod_cast ((basis_iff.mp hS).1 p hp).pos)))) he
  rwa [prod_empty] at h

#print axioms basis_size
#print axioms pool_pos

end ZwsAudit.Cap
end
