import ZwsCheckDickman

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! A nonnegative test built from three fixed parameters of the new
squarefree weight. It vanishes at semiprimes, even before clipping. -/

def selector (m : ℕ) := 4 * (dye (1/2) m * (1-4*dye (1/2) m))^2

theorem split_selector (m : ℕ) :
    selector m = 4*dye (1/4) m - 32*dye (1/8) m + 64*dye (1/16) m := by
  unfold selector dye
  split
  · rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num,
        show (1:ℝ)/8 = (1/2:ℝ)^3 by norm_num,
        show (1:ℝ)/16 = (1/2:ℝ)^4 by norm_num]
    simp only [←pow_mul, Nat.mul_comm _ (ArithmeticFunction.cardFactors m)]
    simp only [pow_mul]
    ring
  · norm_num

theorem selector_nonneg (m : ℕ) : 0 ≤ selector m := by unfold selector; positivity

theorem selector_true (h : m.Prime) : selector m = 1 := by
  norm_num [selector,dye,h.squarefree,ArithmeticFunction.cardFactors_apply_prime h]

theorem selector_semiprime (h : Partner m) (u : ¬m.Prime) : selector m = 0 := by
  rw [selector,dye,ArithmeticFunction.cardFactors_apply,
    semiprime_iff_length.mp (h.resolve_left u)]
  split <;> norm_num

theorem selector_composite (n : 1 < m) (h : ¬ m.Prime) : selector m ≤ 1/64 := by
  have i := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr n)
  have j : m.primeFactorsList.length ≠ 1 := mt prime_iff_length.mpr h
  have a₁ : 0 ≤ dye (1/2) m := by unfold dye; split <;> positivity
  have a₂ : dye (1/2) m ≤ 1/4 := by
    rw [dye,ArithmeticFunction.cardFactors_apply]
    split
    · calc
        _ ≤ ((1:ℝ)/2)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    · norm_num
  have a₃ : 0 ≤ dye (1/2) m * (1-4*dye (1/2) m) := mul_nonneg a₁ (by linarith)
  have a₄ : dye (1/2) m * (1-4*dye (1/2) m) ≤ 1/16 := by
    nlinarith only [sq_nonneg (dye (1/2) m - 1/8)]
  unfold selector
  linarith only [pow_le_pow_left₀ a₃ a₄ 2]

theorem selector_le (n : 1 < m) : selector m ≤ 1 := by
  by_cases h : m.Prime
  · exact (selector_true h).le
  · exact (selector_composite n h).trans (by norm_num)

#print axioms split_selector
#print axioms selector_true
#print axioms selector_semiprime
#print axioms selector_composite
#print axioms selector_le

end ZwsAudit
end
