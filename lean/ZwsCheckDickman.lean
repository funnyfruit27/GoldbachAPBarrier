import ZwsCheckTest

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The literal weight in the new squarefree-character task. The identity below
does not assume that its untwisted estimate still holds with a gain inserted. -/

def dye (t : ℝ) (m : ℕ) : ℝ :=
  if Squarefree m then t ^ ArithmeticFunction.cardFactors m else 0
def testWeight (m : ℕ) := 4*dye (1/2) m - dye 1 m
def measured (N : ℕ) (t : ℝ) := ∑ m∈middle N, gain N m * dye t m

theorem weight_prime (u : m.Prime) : testWeight m = 1 := by
  norm_num [testWeight,dye,u.squarefree,ArithmeticFunction.cardFactors_apply_prime u]

theorem weight_double (u : Partner m) (v : ¬m.Prime) : testWeight m = 0 := by
  have h := semiprime_iff_length.mp (u.resolve_left v)
  rw [testWeight,dye,dye,ArithmeticFunction.cardFactors_apply,h]
  split <;> norm_num

theorem gain_zero (n : 1024 ≤ N) (h : m ∈ center N)
    (u : ¬ (Partner m ∧ (N-m).Prime)) : gain N m = 0 :=
  max_eq_right (nonpositive n h u)

theorem single_gain (n : 1024 ≤ N) (h : m∈center N) :
    gain N m * testWeight m = mirror N m := by
  rw [mirror_exact n h]
  by_cases u : Partner m ∧ (N-m).Prime
  · by_cases v : m.Prime
    · rw [ite_eq_left ⟨v,u.2⟩,weight_prime v,gain,(true_pair n h v u.2).1,
          max_eq_left (mul_nonneg c_pos.le b_pos.le),mul_one]
    · rw [ite_eq_right (fun h => v h.1),weight_double u.1 v,mul_zero]
  · rw [gain_zero n h u,zero_mul,ite_eq_right (fun h => u ⟨.inl h.1,h.2⟩)]

theorem identity (n : 1024 ≤ N) : 4*measured N (1/2)-measured N 1 = both N := by
  unfold measured both
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [←single_gain n (mem_filter.mp hm).1,testWeight]
  ring

theorem exact_test (n : 1024 ≤ N) :
    share N ↔ total N/(1000*(k N:ℝ)) ≤ 4*measured N (1/2)-measured N 1 := by
  rw [identity n]
  rfl

#print axioms weight_double
#print axioms single_gain
#print axioms identity
#print axioms exact_test

end ZwsAudit
end
