import ZwsCheckCapPowers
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

theorem triple_row (hw : Window n a b) (hxy : Hinge.band x H) (hy : y < 1-x)
    (hp : p ∈ Hinge.triples n a b t x) :
    Hinge.rest (n-p) ∈ factorsAt n t x ∧ p ∈ twinSet n a b (Hinge.rest (n-p)) (level n y) := by
  obtain ⟨ha,hp',hq,_,h1,h2,h3,hd⟩ := Hinge.top_range hw hxy hp
  have hn : 1 < (n:ℝ) := by exact_mod_cast (by have := hw.large;omega : 1 < n)
  have hu := (Real.rpow_lt_rpow_of_exponent_lt hn hy).trans_le h3
  refine ⟨in_factors.mpr ⟨hp',h1,h2,hd⟩,mem_filter.mpr ⟨ha,_,hq,?_,
    (Hinge.rest_mul (Hinge.inside hw ha).1).symm⟩⟩
  exact (Nat.floor_lt (by positivity)).mpr hu

theorem triple_upper (hw : Window n a b) (hxy : Hinge.band x H) (hy : y < 1-x)
    (t : ℝ) :
    Hinge.prime3 n a b t x ≤
      ∑ r ∈ factorsAt n t x, Real.log r * row n a b r (level n y) := by
  have ht := fun p (hp : p ∈ Hinge.triples n a b t x) => triple_row hw hxy hy hp
  rw [Hinge.prime3,← sum_fiberwise_of_maps_to (t:=factorsAt n t x)
    (fun p hp => (ht p hp).1) (fun p => logWeight p * logWeight (Hinge.rest (n-p)))]
  refine sum_le_sum fun r hr => ?_
  have hp := (in_factors.mp hr).1
  have h0 := Real.log_nonneg (by exact_mod_cast hp.pos : (1:ℝ)≤r)
  rw [row,mul_sum]
  have hsub : (Hinge.triples n a b t x).filter (fun p => Hinge.rest (n-p) = r)
      ⊆ twinSet n a b r (level n y) := by
    intro p h
    rw [← (mem_filter.mp h).2]
    exact (ht p (mem_filter.mp h).1).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun p hp _ => mul_nonneg h0 (log_weight_nn hw (mem_filter.mp hp).1)))
  refine le_of_eq (sum_congr rfl fun p h => ?_)
  rw [(mem_filter.mp h).2,mul_comm]
  rfl

#print axioms triple_upper

end ZwsAudit.Cap
end
