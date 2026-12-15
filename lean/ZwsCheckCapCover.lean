import ZwsCheckCapBucket

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem prime_basis (hd : d ∈ Icc 1 Z) : d.primeFactors ∈ basis 1 Z := by
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  have hp : primes d.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h
  exact basis_iff.mpr ⟨hp,fun p h hh => (hp _ h).not_dvd_one hh,
    (Nat.le_of_dvd hd1 (Nat.prod_primeFactors_dvd d)).trans hd2⟩

theorem harmonic_pool (Z : ℕ) : (harmonic Z:ℝ) ≤ poolSum 1 Z := by
  have he : ∑ S ∈ basis 1 Z, harmonicAt Z S = ∑ d ∈ Icc 1 Z, (d:ℝ)⁻¹ :=
    sum_fiberwise_of_maps_to (fun _ hd => prime_basis hd) (fun d => (d:ℝ)⁻¹)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  rw [← he]
  exact sum_le_sum fun _ h => bucket_le (basis_iff.mp h).1 Z

def scale (M : ℕ) := ∏ p ∈ M.primeFactors, (1 + ((p:ℝ)-1)⁻¹)

theorem scale_eq (M : ℕ) :
    scale M = ∑ S ∈ M.primeFactors.powerset, weightAt S := by
  rw [scale]
  simp_rw [add_comm (1:ℝ)]
  rw [prod_add]
  simp [weightAt]

theorem weight_nn (hp : primes S) : 0 ≤ weightAt S :=
  prod_nonneg fun p h => inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hp p h).pos))

theorem split_cover (hm : 1 ≤ M) (hs : S ∈ basis 1 Z) :
    S ∩ M.primeFactors ∈ M.primeFactors.powerset ∧ S \ M.primeFactors ∈ basis M Z := by
  have hp := (basis_iff.mp hs).1
  refine ⟨mem_powerset.mpr inter_subset_right,basis_iff.mpr
    ⟨hp.mono sdiff_subset,?_,(modulus_mono hp sdiff_subset).trans (basis_iff.mp hs).2.2⟩⟩
  intro p h hd
  exact (mem_sdiff.mp h).2 ((hp p (mem_sdiff.mp h).1).mem_primeFactors hd (by omega))

theorem inter_union_sdiff (S T : Finset ℕ) : (S ∩ T) ∪ (S \ T) = S := by
  ext p
  simp only [mem_union,mem_inter,Finset.mem_sdiff]
  tauto

theorem cover_bound (hm : 1 ≤ M) (Z : ℕ) : poolSum 1 Z ≤ scale M * poolSum M Z := by
  let F := fun S : Finset ℕ => (S ∩ M.primeFactors,S \ M.primeFactors)
  let U := M.primeFactors.powerset ×ˢ basis M Z
  let G := fun X : Finset ℕ × Finset ℕ => weightAt X.1 * weightAt X.2
  have subs : (basis 1 Z).image F ⊆ U := by
    intro v hv
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr (split_cover hm hs)
  have hi : Set.InjOn F (basis 1 Z : Set (Finset ℕ)) := by
    intro S _ T _ h
    have eq := congrArg (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) h
    simpa only [F,inter_union_sdiff] using eq
  calc
    _ = ∑ X ∈ (basis 1 Z).image F, G X := by
      rw [sum_image hi]
      refine sum_congr rfl fun S _ => ?_
      dsimp [F,G,weightAt]
      rw [← prod_union (show Disjoint (S ∩ M.primeFactors) (S \ M.primeFactors) from
        disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2),
        inter_union_sdiff]
    _ ≤ ∑ X ∈ U, G X := by
      refine sum_le_sum_of_subset_of_nonneg subs ?_
      intro X hx _
      obtain ⟨hu,hv⟩ := mem_product.mp hx
      exact mul_nonneg (weight_nn (fun _ h => Nat.prime_of_mem_primeFactors
        (mem_powerset.mp hu h))) (weight_nn (basis_iff.mp hv).1)
    _ = _ := by
      rw [scale_eq,poolSum,Finset.sum_mul_sum,sum_product]
      rfl

#print axioms harmonic_pool
#print axioms cover_bound

end ZwsAudit.Cap
end
