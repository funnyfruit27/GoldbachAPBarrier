import ZwsCheckCapSetup

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def bucket (Z : ℕ) (S : Finset ℕ) := (Icc 1 Z).filter (fun d => d.primeFactors = S)
def harmonicAt (Z : ℕ) (S : Finset ℕ) := ∑ d ∈ bucket Z S, (d:ℝ)⁻¹

theorem in_bucket : d ∈ bucket Z S ↔ (1 ≤ d ∧ d ≤ Z) ∧ d.primeFactors = S := by
  simp only [bucket,mem_filter,mem_Icc]

theorem drop_one (hp : p.Prime) (hs : p ∉ S) (he : d ∈ bucket Z (insert p S)) :
    d / p ∈ bucket Z S ∪ bucket Z (insert p S) ∧ d / p * p = d := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := in_bucket.mp he
  have hd : p ∣ d := Nat.dvd_of_mem_primeFactors (h3.symm ▸ mem_insert_self p S)
  have hu : d / p * p = d := Nat.div_mul_cancel hd
  have hx : 0 < d / p := Nat.div_pos (Nat.le_of_dvd h1 hd) hp.pos
  have hy : d / p ≤ Z := (Nat.div_le_self _ _).trans h2
  have hz := Nat.primeFactors_mul hx.ne' hp.ne_zero
  rw [hu,h3,hp.primeFactors] at hz
  refine ⟨?_,hu⟩
  rw [mem_union,in_bucket,in_bucket]
  by_cases h : p ∈ (d/p).primeFactors
  · right
    refine ⟨⟨hx,hy⟩,?_⟩
    ext q
    have hq := Finset.ext_iff.mp hz q
    by_cases heq : q = p
    · simp [heq,h]
    simpa only [mem_insert,mem_union,mem_singleton,heq,false_or,or_false] using hq.symm
  left
  refine ⟨⟨hx,hy⟩,?_⟩
  ext q
  by_cases heq : q = p
  · simp [heq,h,hs]
  simpa only [mem_insert,mem_union,mem_singleton,heq,false_or,or_false] using (Finset.ext_iff.mp hz q).symm

theorem harmonic_step (hp : p.Prime) (hs : p ∉ S) (Z : ℕ) :
    (p:ℝ) * harmonicAt Z (insert p S) ≤ harmonicAt Z S + harmonicAt Z (insert p S) := by
  let f := fun d => d / p
  let I := bucket Z (insert p S)
  have hi : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    exact (drop_one hp hs hi).2.symm.trans
      ((congrArg (fun z => z*p) he).trans (drop_one hp hs hj).2)
  have hu : I.image f ⊆ bucket Z S ∪ I := by
    intro i hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact (drop_one hp hs hd).1
  calc
    _ = ∑ d ∈ I.image f, (d:ℝ)⁻¹ := by
      rw [sum_image hi,harmonicAt,mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hh : ((f d):ℝ) * p = d := by exact_mod_cast (drop_one hp hs hd).2
      rw [← hh,mul_inv,← mul_assoc,mul_comm (p:ℝ),mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero),mul_one]
    _ ≤ ∑ d ∈ bucket Z S ∪ I, (d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hdis : Disjoint (bucket Z S) I := by
        refine disjoint_left.mpr fun m h h' => ?_
        have he := (in_bucket.mp h).2.symm.trans (in_bucket.mp h').2
        exact hs (he.symm ▸ mem_insert_self p S)
      rw [sum_union hdis]
      exact le_rfl

theorem bucket_le (hp : primes S) (Z : ℕ) :
    harmonicAt Z S ≤ weightAt S := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : bucket Z ∅ ⊆ {1} := by
      intro d hd
      obtain ⟨⟨hd1,_⟩,he⟩ := in_bucket.mp hd
      rw [Nat.primeFactors_eq_empty] at he
      exact mem_singleton.mpr (by omega)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    simp [weightAt]
  | @insert p S hs ih =>
    have h := hp p (mem_insert_self _ _)
    have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
    have h1 := harmonic_step h hs Z
    have h2 := ih (hp.mono (subset_insert _ _))
    rw [weightAt,prod_insert hs,← div_eq_inv_mul,le_div_iff₀ hh]
    unfold weightAt at h2
    linarith only [h1,h2]

#print axioms bucket_le

end ZwsAudit.Cap
end
