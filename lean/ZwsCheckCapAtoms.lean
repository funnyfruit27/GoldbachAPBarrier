import ZwsCheckCapError

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem cut_prod (hs : S ⊆ P) (f : ℕ → ℝ) :
    (∏ p ∈ P, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
  rw [← prod_filter,show P.filter (· ∈ S) = S by
    ext p
    simp only [mem_filter,and_iff_right_of_imp (fun hp => hs hp)]]

theorem size_bound (ev : Even n) (he : Price n) (hp : primes P) (hm : modulus P ≤ n)
    (hw : W ⊆ P) (S T : Finset ℕ) :
    size P (atomA n W S T) (atomB n W S T) ≤ 2^W.card * Real.log n ^ 2 := by
  refine (prod_le_prod₀ (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun p h => atom_size (S:=S) (T:=T) (W:=W) ev (hp p h))).trans ?_
  rw [prod_mul_distrib,cut_prod hw (fun _ => 2),prod_const]
  exact mul_le_mul_of_nonneg_left (mass_budget he hp hm) (by positivity)

theorem atom_formula (hs : Disjoint W S) (ht : Disjoint W T) (n m : ℕ)
    (hp : p ∈ W ∪ (S ∪ T)) :
    atomA n W S T p * flag m p + atomB n W S T p =
    (if p ∈ W then 1 - flag m p else 1) *
    (if p ∈ S then localMass n p - flag m p else 1) *
    (if p ∈ T then localMass n p - flag m p else 1) := by
  by_cases h : p ∈ W
  · have h1 := disjoint_left.mp hs h
    have h2 := disjoint_left.mp ht h
    simp [atomA,atomB,h,h1,h2,sub_eq_neg_add]
  have hh := (mem_union.mp hp).resolve_left h
  have h0 : flag m p ^ 2 = flag m p := by unfold flag; split <;> norm_num
  by_cases h1 : p ∈ S
  · by_cases h2 : p ∈ T
    · simp only [atomA,atomB,h,h1,h2,mem_inter,and_self,ite_true,ite_false]
      nlinarith only [h0]
    simp [atomA,atomB,h,h1,h2,sub_eq_neg_add]
  have h2 := (mem_union.mp hh).resolve_left h1
  simp [atomA,atomB,h,h1,h2,sub_eq_neg_add]

theorem product_formula (hs : Disjoint W S) (ht : Disjoint W T) (n m : ℕ) :
    affine (W ∪ (S ∪ T)) (atomA n W S T) (atomB n W S T) (flag m) =
      Sieve.density (flag m) W * probe n S (flag m) * probe n T (flag m) := by
  let P := W ∪ (S ∪ T)
  have h1 : W ⊆ P := subset_union_left
  have h2 : S ⊆ P := subset_union_left.trans subset_union_right
  have h3 : T ⊆ P := subset_union_right.trans subset_union_right
  rw [affine,prod_congr rfl (fun _ hp => atom_formula hs ht n m hp),
    prod_mul_distrib,prod_mul_distrib,cut_prod h1,cut_prod h2,cut_prod h3]
  rfl

#print axioms product_formula
#print axioms size_bound

end ZwsAudit.Cap
end
