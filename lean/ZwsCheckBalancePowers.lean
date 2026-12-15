import ZwsCheckBalanceMain

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def excess (s : ℕ) := Λ s - theta s

theorem excess_eq (s : ℕ) : excess s = if ¬s.Prime then Λ s else 0 := by
  by_cases hp : s.Prime
  · simp [excess,theta,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp [excess,theta,hp]

theorem excess_pos (s : ℕ) : 0 ≤ excess s := by
  rw [excess_eq]
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  exact le_rfl

theorem excess_sum (hm : 1 ≤ m) :
    ∑ s ∈ Icc 1 m, excess s ≤ 2 * Real.sqrt m * Real.log m := by
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (by exact_mod_cast hm : (1:ℝ) ≤ m))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,← Icc_add_one_left_eq_Ioc,
    show (0:ℕ)+1=1 by rfl,sum_filter]
  exact le_of_eq (sum_congr rfl fun s _ => excess_eq s)

def highTail (n u : ℕ) := ∑ s ∈ Ioc u n, excess s / (s:ℝ)

theorem tail_block (_hn : 1 ≤ n) (hu : 1 ≤ u) (hm : m ≤ n) (h : m ≤ 4*u) :
    highTail m u ≤ 4 * Real.log n / Real.sqrt u := by
  by_cases hx : m ≤ u
  · rw [highTail,Ioc_eq_empty_of_le hx,sum_empty]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (Real.sqrt_nonneg _)
  have hp : (0:ℝ)<u := by exact_mod_cast hu
  have hq : (0:ℝ)< m := by exact_mod_cast (by omega : 0< m)
  have hm0 := Real.log_natCast_nonneg m
  have hh : Real.sqrt m ≤ 2 * Real.sqrt u := by
    have hi := Real.sqrt_le_sqrt (by exact_mod_cast h : (m:ℝ) ≤ 4*u)
    rwa [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num] at hi
  have hl := Real.log_le_log hq (Nat.cast_le.mpr hm)
  calc
    _ ≤ ∑ s ∈ Ioc u m, excess s / (u:ℝ) := by
      refine sum_le_sum fun s hs =>
        div_le_div_of_nonneg_left (excess_pos _) hp (Nat.cast_le.mpr (mem_Ioc.mp hs).1.le)
    _ ≤ (∑ s ∈ Icc 1 m, excess s) / (u:ℝ) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
        (fun s hs => mem_Icc.mpr ⟨hu.trans (mem_Ioc.mp hs).1.le,(mem_Ioc.mp hs).2⟩)
        (fun s _ _ => excess_pos s)) hp.le
    _ ≤ 2 * (2*Real.sqrt u) * Real.log n / (u:ℝ) := by
      refine div_le_div_of_nonneg_right ((excess_sum (by omega : 1 ≤ m)).trans ?_) hp.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hl hm0 (by positivity)
    _ = _ := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      nlinarith only [congrArg (fun x : ℝ => Real.log n * x) (Real.mul_self_sqrt hp.le)]

theorem high_tail_bound (hn : 1 ≤ n) (hu : 1 ≤ u) :
    highTail n u ≤ 8 * Real.log n / Real.sqrt u := by
  induction k : n-u using Nat.strong_induction_on generalizing u with
  | ind j ih =>
    by_cases ht : n ≤ 4*u
    · have hh := tail_block hn hu le_rfl ht
      exact hh.trans (div_le_div_of_nonneg_right
        (by linarith [Real.log_natCast_nonneg n]) (Real.sqrt_nonneg _))
    have h1 := tail_block hn hu (le_of_not_ge ht) le_rfl
    have h2 := ih (n-4*u) (by omega) (by omega : 1 ≤ 4*u) rfl
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num] at h2
    have he : highTail (4*u) u + highTail n (4*u) = highTail n u := by
      unfold highTail
      exact sum_Ioc_consecutive _ (by omega) (by omega)
    rw [← he]
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))

#print axioms excess_sum
#print axioms tail_block
#print axioms high_tail_bound

end ZwsAudit.Balance
end
