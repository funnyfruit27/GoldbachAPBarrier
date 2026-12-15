import ZwsCheckPositiveLocal
import ZwsCheckPositiveLattice

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {P S T : Finset ℕ}

theorem cut_coprime (hp : ∀ p ∈ S, Nat.Prime p) (ht : T ⊆ S) :
    (modulus (S \ T)).Coprime (modulus T) := by
  rw [modulus,modulus,Nat.coprime_prod_left_iff]
  intro p h
  rw [Nat.coprime_prod_right_iff]
  obtain ⟨hx,hy⟩ := mem_sdiff.mp h
  intro q hq
  exact (Nat.coprime_primes (hp p hx) (hp q (ht hq))).mpr (by rintro rfl; exact hy hq)

theorem cut_safe (hp : ∀ p ∈ S, Nat.Prime p) (hh : survives S r) :
    (modulus S).Coprime r := Nat.Coprime.prod_left
  (fun p ht => (hp p ht).coprime_iff_not_dvd.mpr (hh p ht))

theorem useSecond_prod (n : ℕ) (T : Finset ℕ) : |∏ p ∈ T, useSecond n p| ≤ 1 := by
  rw [Finset.abs_prod]
  apply prod_le_one₀
  · exact fun _ _ => abs_nonneg _
  · intro p _
    unfold useSecond
    split <;> norm_num

theorem inv_mod (S : Finset ℕ) :
    ∏ p ∈ S, (p:ℝ)⁻¹ = (modulus S:ℝ)⁻¹ := by rw [modulus,Nat.cast_prod,prod_inv_distrib]

theorem pair_moment (hw : Window n a b) (hr : 1 ≤ r) (hp : ∀ p ∈ S, Nat.Prime p)
    (hh : survives S r) (ht : T ⊆ S) (u : ℕ) :
    |(∑ s ∈ zone n a b u r, (∏ p ∈ T, flag s p) *
          (∏ p ∈ S \ T, useSecond n p * flag (n-r*s) p)) -
       width n a b u r * ((∏ p ∈ T, (p:ℝ)⁻¹) *
          ∏ p ∈ S \ T, useSecond n p * (p:ℝ)⁻¹)| ≤ 2 := by
  have h1 : ∀ p ∈ T, Nat.Prime p := fun p h => hp p (ht h)
  have h2 : ∀ p ∈ S \ T, Nat.Prime p := fun p h => hp p (mem_sdiff.mp h).1
  have h3 : survives (S \ T) r := fun p h => hh p (mem_sdiff.mp h).1
  have hx := lattice hw hr (mod_pos h2) (mod_pos h1)
    (cut_coprime hp ht) (cut_safe h2 h3) u
  simp only [prod_mul_distrib,inv_mod,flag_mod _ h1,flag_mod _ h2]
  simp_rw [mul_left_comm _ (∏ p ∈ S \ T, useSecond n p) _,← mul_sum]
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (useSecond_prod _ _) hx (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

#print axioms cut_coprime
#print axioms pair_moment

end ZwsAudit.Positive
end
