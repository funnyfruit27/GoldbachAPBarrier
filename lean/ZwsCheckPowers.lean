import ZwsCheckIntervals
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryPrimePowers

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/-
SPDX-License-Identifier: Apache-2.0
Adapts the Chebyshev calculation of lixiang90 and contributors from
GoldbachBinaryPrimePowers at 49ca6da4d784375fd8d1b5425b01e4de4047b2f2.
We keep the genuine pairs in an arbitrary subset and remove the midpoint.
-/
open LixiangAnalyticNumberTheory.PrimeDistribution

def actual (n p : ℕ) := if p = n-p then (0:ℝ) else theta p * theta (n-p)
def higher (p : ℕ) := Λ p - theta p
def leakage (n : ℕ) := 42*Real.sqrt n*Real.log n + Real.log n ^ 2

theorem prime_bounds (p : ℕ) : 0 ≤ theta p ∧ theta p ≤ Λ p := by
  by_cases h : p.Prime
  · have l : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.one_le)
    simp [theta,h,ArithmeticFunction.vonMangoldt_apply_prime,l]
  · simp [theta,h,ArithmeticFunction.vonMangoldt_nonneg]

theorem higher_nonneg (p : ℕ) : 0 ≤ higher p := sub_nonneg.mpr (prime_bounds p).2

theorem high_sum (n : ℕ) :
    ∑ i ∈ Icc 1 (n-1), higher i ≤ 21 * Real.sqrt n := by
  calc
    _ ≤ ∑ i ∈ Icc 1 n, higher i := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.sub_le n 1)) (fun i _ _ => higher_nonneg i)
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [psi_eq_sum_Icc,theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,←sum_sub_distrib]
      rfl
    _ ≤ _ := ((le_abs_self _).trans (abs_psi_sub_theta_le_mul_sqrt n)).trans
      (mul_le_mul_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]) (Real.sqrt_nonneg _))

theorem actual_le (n i : ℕ) : 0 ≤ actual n i ∧ actual n i ≤ coeff n i := by
  have x := prime_bounds i
  have y := prime_bounds (n-i)
  unfold actual coeff
  split
  · exact ⟨le_rfl,mul_nonneg (x.1.trans x.2) (y.1.trans y.2)⟩
  · exact ⟨mul_nonneg x.1 y.1,mul_le_mul x.2 y.2 y.1 (x.1.trans x.2)⟩

theorem von_row (v : p ∈ Icc 1 (n-1)) : Λ p ≤ Real.log n :=
  ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast (mem_Icc.mp v).1)
      (by exact_mod_cast (mem_Icc.mp v).2.trans (Nat.sub_le n 1)))

theorem row_flip (v : p ∈ Icc 1 (n-1)) : n-p ∈ Icc 1 (n-1) := by
  have := mem_Icc.mp v
  exact mem_Icc.mpr (by omega)

theorem single_cost (v : p ∈ Icc 1 (n-1)) :
    coeff n p - actual n p ≤ (higher p + higher (n-p)) * Real.log n +
      (if p = n/2 then Real.log n ^ 2 else 0) := by
  have w := row_flip v
  have r := von_row v
  have s := von_row w
  have k := prime_bounds p
  have h := prime_bounds (n-p)
  have d := k.1.trans (k.2.trans r)
  have x := mul_nonneg (add_nonneg (higher_nonneg p) (higher_nonneg (n-p))) d
  by_cases t : p=n-p
  · have v₁ : p=n/2 := by have := mem_Icc.mp v;omega
    rw [actual,ite_eq_left t,sub_zero,ite_eq_left v₁,coeff,sq]
    exact (mul_le_mul r s (h.1.trans h.2) d).trans (le_add_of_nonneg_left x)
  rw [actual,ite_eq_right t]
  have p₁ := mul_le_mul_of_nonneg_left s (higher_nonneg p)
  have p₂ := mul_le_mul_of_nonneg_left (k.2.trans r) (higher_nonneg (n-p))
  have u : 0 ≤ if p=n/2 then Real.log n ^ 2 else 0 := by split <;> positivity
  unfold higher at p₁ p₂ ⊢
  unfold coeff
  linarith only [p₁,p₂,u]

theorem actual_cost (hn : 1 ≤ n) {s : Finset ℕ} (hs : s ⊆ Icc 1 (n-1)) :
    0 ≤ (∑ i ∈ s, coeff n i) - ∑ i ∈ s, actual n i ∧
    (∑ i ∈ s, coeff n i) - ∑ i ∈ s, actual n i ≤ leakage n := by
  have x (i : ℕ) : 0 ≤ coeff n i - actual n i := sub_nonneg.mpr (actual_le n i).2
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i _ => x i),?_⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => x i)).trans ?_
  refine (sum_le_sum (fun _ h => single_cost h)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,row_symmetry n higher,sum_ite_eq']
  have y := mul_le_mul_of_nonneg_right (high_sum n) hlog
  unfold leakage
  split <;> linarith only [y,sq_nonneg (Real.log n)]

#print axioms high_sum
#print axioms actual_cost

end ZwsAudit.Windows
end
