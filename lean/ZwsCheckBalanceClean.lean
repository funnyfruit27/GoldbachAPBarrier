import ZwsCheckBalanceDirect
import ZwsCheckBalanceMultiples

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def pureTail (u D : ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ s ∈ m.divisors, if u < s ∧ u < m/s then profile D w (m/s) * theta s else 0

theorem single_tail (hm : m ≤ n) (u D : ℕ) (w : ℕ → ℝ) :
    |tail u D w m - pureTail u D w m| ≤
      ∑ s ∈ Ioc u n, excess s * envelope D w s m := by
  let S := m.divisors.filter (fun s => u < s ∧ u < m/s)
  have hs : S ⊆ Ioc u n := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_filter.mp hs
    obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp h1
    exact mem_Ioc.mpr ⟨h2.1,(Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans hm⟩
  rw [tail,pureTail,← sum_filter,← sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun s _ _ =>
    mul_nonneg (excess_pos _) (env_nonneg _ _ _ _)))
  refine sum_le_sum fun s hs => ?_
  have hd := Nat.dvd_of_mem_divisors (mem_filter.mp hs).1
  rw [← mul_sub,abs_mul,← excess,abs_of_nonneg (excess_pos s),mul_comm (excess s)]
  exact mul_le_mul_of_nonneg_right (env_dominates hd D w) (excess_pos s)

def priceNorm (D : ℕ) (w : ℕ → ℝ) := ∑ d ∈ Icc 1 D, |w d| / (d:ℝ)

theorem tail_change (hw : Window n a b) (u D : ℕ) (w : ℕ → ℝ) :
    |response n a b (tail u D w) - response n a b (pureTail u D w)| ≤
      Real.log n * ((n:ℝ) * priceNorm D w * highTail n u) := by
  rw [response,response,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ samples a b, Real.log n *
        (∑ s ∈ Ioc u n, excess s * envelope D w s (n-p)) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (logLeft hw hp).1]
      exact mul_le_mul (logLeft hw hp).2 (single_tail (Nat.sub_le n p) u D w)
        (abs_nonneg _) (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,highTail]
      conv_rhs => arg 2; rw [mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (Real.log_natCast_nonneg _)
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (env_sum hw w D s) (excess_pos _)).trans ?_
      exact le_of_eq (by unfold priceNorm; ring)

#print axioms single_tail
#print axioms tail_change

end ZwsAudit.Balance
end
