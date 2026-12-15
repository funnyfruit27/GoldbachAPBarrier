import ZwsCheckMomentRank
import ZwsCheckSliceMain

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
variable {v : Fin k → ℕ} {d x : ℕ} {J : Finset (Fin k)}

lemma factor_image (hp : primes v) (hi : Function.Injective v) (J : Finset (Fin k)) :
    (∏ i ∈ J, v i).primeFactors = J.image v := by
  have he : ∏ q ∈ J.image v, q = ∏ i ∈ J, v i := prod_image hi.injOn
  rw [← he]
  apply Nat.primeFactors_prod
  intro q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact hp i

lemma prod_inj (hp : primes v) (hi : Function.Injective v) :
    Function.Injective (fun J : Finset (Fin k) => ∏ i ∈ J, v i) := by
  intro J K he
  have h := congrArg Nat.primeFactors he
  simp only [factor_image hp hi] at h
  exact (Finset.image_injective hi) h

lemma prod_onto (hp : primes v) (hs : Squarefree (num v)) (hd : d ∈ (num v).divisors) :
    ∃ J : Finset (Fin k), ∏ i ∈ J, v i = d := by
  have hi := (num_sqfree hp).mp hs
  have h := Nat.dvd_of_mem_divisors hd
  have h1 : d.primeFactors ⊆ Finset.univ.image v := by
    rw [← factor_image hp hi]
    exact Nat.primeFactors_mono h hs.ne_zero
  let J := Finset.univ.filter (fun i => v i ∈ d.primeFactors)
  have hj : J.image v = d.primeFactors := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hi).2
    intro hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (h1 hq)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hq⟩,rfl⟩
  refine ⟨J,?_⟩
  have he : ∏ q ∈ J.image v, q = ∏ i ∈ J, v i := prod_image hi.injOn
  rw [← he,hj,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd h)]

lemma mob_prod (hp : primes v) (hs : Squarefree (num v)) (J : Finset (Fin k)) :
    mob (∏ i ∈ J, v i) = (-1:ℝ)^J.card := by
  have hi := (num_sqfree hp).mp hs
  have hd : (∏ i ∈ J, v i) ∣ num v := prod_dvd_prod_of_subset _ _ _ (subset_univ J)
  have hh := hs.squarefree_of_dvd hd
  have he := (Nat.squarefree_iff_nodup_primeFactorsList hh.ne_zero).mp hh
  have hk : ArithmeticFunction.cardFactors (∏ i ∈ J, v i) = J.card := by
    rw [ArithmeticFunction.cardFactors_apply,← List.toFinset_card_of_nodup he]
    show (∏ i ∈ J, v i).primeFactors.card = _
    rw [factor_image hp hi,card_image_of_injective _ hi]
  rw [mob,ArithmeticFunction.moebius_apply_of_squarefree hh,hk]
  push_cast
  rfl

theorem mark_diff (hp : primes v) (hs : Squarefree (num v)) (n : ℕ) (f : ℝ → ℝ) :
    mark n f (num v) = diff f (coords v n) := by
  symm
  unfold diff mark
  apply sum_bij (fun J _ => ∏ i ∈ J, v i)
  · exact fun J _ => Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (subset_univ J),
      hs.ne_zero⟩
  · exact fun _ _ _ _ he => prod_inj hp ((num_sqfree hp).mp hs) he
  · intro d hd
    obtain ⟨J,hJ⟩ := prod_onto hp hs hd
    exact ⟨J,mem_powerset.mpr (subset_univ _),hJ⟩
  intro J _
  rw [mob_prod hp hs,coordinate,Nat.cast_prod,Real.log_prod (fun i _ => by
    exact_mod_cast (hp i).ne_zero),Finset.sum_div]
  rfl

#print axioms factor_image
#print axioms mob_prod
#print axioms mark_diff

end ZwsAudit.Moment
end
