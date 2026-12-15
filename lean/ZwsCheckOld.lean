import ZwsCheckGap
import ZwsCheckSize

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! The quadratic gap also sharpens the original nine-term test. -/

theorem high_selector (h : 4 ≤ m.primeFactorsList.length) : selector m ≤ 9/1024 := by
  let x := dye (1/2) m
  have a₀ : 0 ≤ x := by unfold x dye; split <;> positivity
  have u : x ≤ 1/16 := by
    unfold x dye
    split
    · rw [ArithmeticFunction.cardFactors_apply]
      have y := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
      norm_num at y
      exact y
    · norm_num
  have p₀ : 0 ≤ x*(1-4*x) := mul_nonneg a₀ (by linarith)
  have p₁ : x*(1-4*x) ≤ 3/64 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (by linarith : 0 ≤ 3/4-4*x)]
  change 4*(x*(1-4*x))^2 ≤ _
  linarith only [pow_le_pow_left₀ p₀ p₁ 2]

theorem smaller (n : 1024 ≤ N) (h : m ∈ center N)
    (w : 3 ≤ excessDegree N m) : jointWeight N m ≤ 9/1024 := by
  have p₀ := degree_sum n h
  have j := center_gt_one (by omega) h
  have v := center_gt_one (by omega) (reflect_center h)
  unfold jointWeight
  by_cases x : m.Prime
  · have a₁ := prime_iff_length.mp x
    rw [selector_true x,one_mul]
    exact high_selector (by omega)
  by_cases y : (N-m).Prime
  · have a₂ := prime_iff_length.mp y
    rw [selector_true y,mul_one]
    exact high_selector (by omega)
  exact (mul_le_mul (selector_composite j x) (selector_composite v y)
    (selector_nonneg _) (by norm_num)).trans (by norm_num)

theorem single_old (n : 1024 ≤ N) (h : m ∈ center N) :
    mirror N m - jointWeight N m ^ 1 * rawReflectedTerm N m ≤ 9/1024 * localLoss N m := by
  have u : 0 ≤ 9/1024 * localLoss N m := mul_nonneg (by norm_num) (le_max_right ..)
  rw [mirror_exact n h,pow_one]
  by_cases w : m.Prime ∧ (N-m).Prime
  · rw [ite_eq_left w,jointWeight,selector_true w.1,selector_true w.2,one_mul,one_mul,
      rawReflectedTerm,(true_pair n h w.1 w.2).1,sub_self]
    exact u
  rw [ite_eq_right w,zero_sub]
  by_cases t₁ : 3 ≤ excessDegree N m
  · have v : 0 ≤ -rawReflectedTerm N m := neg_nonneg.mpr (sign_tail n h (by omega))
    rw [←mul_neg,localLoss,max_eq_left v]
    exact mul_le_mul_of_nonneg_right (smaller n h t₁) v
  by_cases y : excessDegree N m = 2
  · rw [quadratic_zero n h y,mul_zero,neg_zero]
    exact u
  have z := mt (degree_zero n h).mp w
  have a₀ := degree_sum n h
  have a₁ := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one (by omega) h))
  have a₂ := List.length_pos_iff.mpr
    ((Nat.primeFactorsList_ne_nil (N-m)).mpr (center_gt_one (by omega) (reflect_center h)))
  have vanish {i : ℕ} (hi : i.primeFactorsList.length=2) : selector i = 0 :=
    selector_semiprime (.inr (semiprime_iff_length.mpr hi))
      (mt prime_iff_length.mp (by omega))
  have r : jointWeight N m = 0 := by
    unfold jointWeight
    rcases (show m.primeFactorsList.length=2 ∨ (N-m).primeFactorsList.length=2 by omega)
      with e₁|e₂
    · rw [vanish e₁,zero_mul]
    · rw [vanish e₂,mul_zero]
  rw [r,zero_mul,neg_zero]
  exact u

theorem old_improved (n : 1024 ≤ N) :
    both N - filteredNet 1 N ≤ 9/1024 * negativeMass N := by
  rw [both,filteredNet,negativeMass,←sum_sub_distrib,mul_sum]
  exact sum_le_sum fun i h => single_old n (mem_filter.mp h).1

#print axioms smaller
#print axioms old_improved

end ZwsAudit.Nine
end
