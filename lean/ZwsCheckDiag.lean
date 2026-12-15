import ZwsCheckPrecision

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Normalized diagonal correlations for the actual signed price. -/

def excessDegree (N m : ℕ) :=
  m.primeFactorsList.length + (N-m).primeFactorsList.length - 2

def clean (N m : ℕ) : Prop := Squarefree m ∧ Squarefree (N-m)
def pairKernel (N m : ℕ) (z : ℝ) : ℝ :=
  if clean N m then z ^ excessDegree N m else 0

def corr (N : ℕ) (z w : ℝ) :=
  ∑ m ∈ middle N, dye z m * dye w (N-m) * rawReflectedTerm N m
def value (N : ℕ) (z : ℝ) :=
  ∑ m ∈ middle N, pairKernel N m z * rawReflectedTerm N m

theorem degree_sum (n : 1024 ≤ N) (h : m ∈ center N) :
    2 + excessDegree N m = m.primeFactorsList.length + (N-m).primeFactorsList.length := by
  have v := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one (by omega) h))
  have u := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil (N-m)).mpr (center_gt_one (by omega) (reflect_center h)))
  unfold excessDegree
  omega

theorem degree_zero (n : 1024 ≤ N) (h : m ∈ center N) :
    excessDegree N m = 0 ↔ m.Prime ∧ (N-m).Prime := by
  rw [prime_iff_length,prime_iff_length]
  have t₁ := degree_sum n h
  have v := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one (by omega) h))
  have u := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil (N-m)).mpr (center_gt_one (by omega) (reflect_center h)))
  omega

theorem sign_tail (n : 1024 ≤ N) (h : m ∈ center N)
    (d₀ : 2 ≤ excessDegree N m) : rawReflectedTerm N m ≤ 0 := by
  apply nonpositive n h
  intro ⟨u,v⟩
  have a₁ := (partner_iff_length (center_gt_one (by omega) h)).mp u
  have a₂ := prime_iff_length.mp v
  have t₁ := degree_sum n h
  omega

theorem pair_scale (n : 1024 ≤ N) (h : m ∈ center N) (z : ℝ) :
    z^2 * pairKernel N m z = dye z m * dye z (N-m) := by
  unfold pairKernel clean dye
  by_cases a₁ : Squarefree m
  · by_cases a₂ : Squarefree (N-m)
    · rw [ite_eq_left ⟨a₁,a₂⟩,ite_eq_left a₁,ite_eq_left a₂,←pow_add,
        ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_apply,
        degree_sum n h,pow_add]
    · simp [a₂]
  · simp [a₁]

theorem same_parameter (n : 1024 ≤ N) (z : ℝ) :
    z^2 * value N z = corr N z z := by
  unfold value corr
  rw [mul_sum]
  exact sum_congr rfl fun i h => by rw [←mul_assoc,pair_scale n (mem_filter.mp h).1]

theorem at_zero (n : 1024 ≤ N) : value N 0 = both N := by
  unfold value both
  refine sum_congr rfl fun i h => ?_
  have j := (mem_filter.mp h).1
  rw [mirror_exact n j]
  by_cases u : i.Prime ∧ (N-i).Prime
  · have a₁ : clean N i := ⟨u.1.squarefree,u.2.squarefree⟩
    rw [ite_eq_left u,pairKernel,ite_eq_left a₁,(degree_zero n j).mpr u,pow_zero,
      one_mul,rawReflectedTerm,(true_pair n j u.1 u.2).1]
  · simp [u,pairKernel,zero_pow (mt (degree_zero n j).mp u)]

theorem nine (N : ℕ) :
    filteredNet 1 N =
      16 * corr N (1/4) (1/4) - 128 * corr N (1/4) (1/8) + 256 * corr N (1/4) (1/16)
      -128 * corr N (1/8) (1/4) + 1024 * corr N (1/8) (1/8) - 2048 * corr N (1/8) (1/16)
      +256 * corr N (1/16) (1/4) - 2048 * corr N (1/16) (1/8) + 4096 * corr N (1/16) (1/16) := by
  unfold filteredNet corr
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [jointWeight,pow_one,split_selector,split_selector]
  ring

#print axioms nine
#print axioms sign_tail
#print axioms at_zero
#print axioms same_parameter

end ZwsAudit.Nine
end
