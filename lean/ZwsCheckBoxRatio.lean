import ZwsCheckBoxLaw

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi zf : ι → ℕ}

def Far (ε : ℝ) (lo : ι → ℕ) : Prop :=
  ∀ i, 1+ε ≤ ε * ((lo i:ℝ) - 1)

theorem hit (hp : Nat.Prime p) (hz : zf ∈ tuples lo hi) (h : p ∣ val zf) :
    ∃ i, p = zf i := by
  obtain ⟨i,_,hi'⟩ := (hp.prime.dvd_finsetProd_iff zf).mp h
  exact ⟨i,((Nat.dvd_prime (in_tuples.mp hz i).2.2).mp hi').resolve_left hp.ne_one⟩

theorem hits (hp : primes P) (hz : zf ∈ tuples lo hi) :
    (P.filter (· ∣ val zf)).card ≤ Fintype.card ι := by
  suffices hs : P.filter (· ∣ val zf) ⊆ univ.image zf by
    exact (card_le_card hs).trans (card_image_le.trans (card_univ.le))
  intro p h
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  obtain ⟨i,hi'⟩ := hit (hp _ ha) hz hb
  exact mem_image.mpr ⟨i,mem_univ _,hi'.symm⟩

theorem tiny (he : 0 < ε) (hf : Far ε lo) (hp : p.Prime)
    (hz : zf ∈ tuples lo hi) (hd : p ∣ val zf) (n : ℕ) :
    1 ≤ (1+ε) * (1-localMass n p) := by
  obtain ⟨i,hi'⟩ := hit hp hz hd
  have hh : (lo i : ℝ) < p := by rw [hi'];exact_mod_cast (in_tuples.mp hz i).1
  have hv : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (1+ε) * ((p:ℝ)-1)⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0<(p:ℝ)-1)]
    exact (hf i).trans (mul_le_mul_of_nonneg_left (by linarith) he.le)
  rw [Sieve.mass_prime n hp]
  split <;> linarith

theorem ratio (ev : Even n) (he : 0 < ε) (hf : Far ε lo) (hp : primes P)
    (hz : zf ∈ tuples lo hi) (U : Finset ℕ) :
    law (localMass (n*val zf)) P U ≤ (1+ε)^(Fintype.card ι) * law (localMass n) P U := by
  have nn (m : ℕ) (hm : Even m) (p : ℕ) (i : p ∈ P) :
      0 ≤ if p ∈ U then localMass m p else 1-localMass m p := by
    obtain ⟨h1,h2,_⟩ := mass_bounds hm (hp p i)
    split <;> linarith
  have hw : 0 ≤ law (localMass n) P U := prod_nonneg (nn n ev)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε) (hits hp hz)) hw)
  rw [← prod_const,prod_filter,law,law,← prod_mul_distrib]
  refine prod_le_prod₀ (nn _ (ev.mul_right _)) ?_
  intro p i
  by_cases hd : p ∣ val zf
  · rw [ite_eq_left hd,Sieve.mass_prime (n*val zf) (hp p i),
      ite_eq_left (dvd_mul_of_dvd_right hd n)]
    split
    · exact mul_nonneg (by positivity) (mass_nonneg _ _)
    rw [sub_zero]
    exact tiny he hf (hp p i) hz hd n
  simp [Sieve.mass_prime _ (hp p i),(hp p i).dvd_mul,hd]

#print axioms ratio

end ZwsAudit.Box
end
