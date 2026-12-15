import ZwsCheckCapAtoms

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem off_pair (hs : Disjoint W S) (ht : Disjoint W T) (he : S ≠ T) (n : ℕ) :
    affine (W ∪ (S ∪ T)) (atomA n W S T) (atomB n W S T) (localMass n) = 0 := by
  have hu : ∃ p ∈ S ∪ T, p ∉ S ∩ T := by
    by_contra! h
    exact he (Subset.antisymm (fun _ hp => (mem_inter.mp (h _ (mem_union_left _ hp))).2)
      (fun _ hp => (mem_inter.mp (h _ (mem_union_right _ hp))).1))
  obtain ⟨p,hp,hp'⟩ := hu
  have hw : p ∉ W := fun h => (mem_union.mp hp).elim (disjoint_left.mp hs h)
    (disjoint_left.mp ht h)
  refine prod_eq_zero (mem_union_right W hp) ?_
  simp [atomA,atomB,hp',hw]

theorem main_pair (hs : Disjoint W S) (n : ℕ) :
    affine (W ∪ (S ∪ S)) (atomA n W S S) (atomB n W S S) (localMass n) =
      Sieve.density (localMass n) W *
        ∏ p ∈ S, (localMass n p * (1-localMass n p)) := by
  rw [affine,union_idempotent,prod_union hs]
  congr 1
  · refine prod_congr rfl (fun p hp => ?_)
    rw [atomA,atomB,ite_eq_left hp,ite_eq_left hp]
    ring
  refine prod_congr rfl (fun p hp => ?_)
  simp only [atomA,atomB,disjoint_left.mp hs.symm hp,ite_false,
    mem_inter,hp,and_self,ite_true]
  ring

theorem density_nonneg (ev : Even n) (hw : primes W) :
    0 ≤ Sieve.density (localMass n) W := by
  refine prod_nonneg fun p hp => ?_
  exact sub_nonneg.mpr ((mass_bounds ev (hw p hp)).2.1.trans (by norm_num))

theorem mass_diag (ev : Even n) (hw : primes W) (hp : primes S)
    (hs : Disjoint W S) (ht : Disjoint W T) :
    affine (W ∪ (S ∪ T)) (atomA n W S T) (atomB n W S T) (localMass n) ≤
      if S = T then Sieve.density (localMass n) W * (∏ p ∈ S, ((p:ℝ)-1)⁻¹) else 0 := by
  split
  next h =>
    subst T
    rw [main_pair hs]
    refine mul_le_mul_of_nonneg_left ?_ (density_nonneg ev hw)
    refine prod_le_prod₀ ?_ ?_
    · intro p h
      obtain ⟨h1,h2,_⟩ := mass_bounds ev (hp p h)
      exact mul_nonneg h1 (sub_nonneg.mpr (by linarith))
    intro p h
    refine (mul_le_of_le_one_right (mass_nonneg _ _) (sub_le_self _ (mass_nonneg _ _))).trans ?_
    rw [mass_prime n (hp p h)]
    split
    · exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hp p h).pos))
    exact le_rfl
  next h => exact le_of_eq (off_pair hs ht h n)

#print axioms off_pair
#print axioms main_pair
#print axioms mass_diag

end ZwsAudit.Cap
end
