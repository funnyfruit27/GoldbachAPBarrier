import ZwsCheckBalanceSummation
import ZwsCheckBalanceSwitch

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def income (n a b u d : ℕ) :=
  ∑ p ∈ samples a b, logWeight p * column (n-p) d u
def correction (n u d : ℕ) :=
  Real.log d * localMass n d + ∑ s ∈ Icc 1 u, Λ s * localMass n (d*s)
def standard (n a b u d : ℕ) :=
  gaps n a b * localMass n d - expected a b * correction n u d

theorem income_eq (n a b u d : ℕ) :
    income n a b u d =
      AP n (samples a b) (gapWeight n) d - Real.log d * AP n (samples a b) logWeight d -
      ∑ s ∈ Icc 1 u, Λ s * AP n (samples a b) logWeight (d*s) := by
  unfold income column
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · rw [AP,AP,sum_filter,sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : d ∣ n-p
    · simp only [hp,ite_true,gapWeight,logGap]; ring
    simp [hp]
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [AP,sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : d*s ∣ n-p <;> simp [hp,mul_comm]

theorem correction_error (hw : Window n a b) (hr : GoodRows n a b K)
    (hu : u ≤ n) (hd : 1 ≤ d) (hd' : d*u ≤ a) :
    |(∑ s ∈ Icc 1 u, Λ s * AP n (samples a b) logWeight (d*s)) -
      expected a b * (∑ s ∈ Icc 1 u, Λ s * localMass n (d*s))| ≤
      (u:ℝ) * (Real.log n * K) := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hk := hr a le_rfl hw.sorted 1 le_rfl (by have := hw.ab.1; omega)
  have hK := (abs_nonneg _).trans hk
  have hc : ((Icc 1 u).card:ℝ) = u := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  conv_rhs => rw [← hc,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun s hs => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hs
  rw [mul_left_comm (expected a b),← mul_sub,abs_mul,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have ht : Λ s ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast h1 : (0:ℝ)<s) (Nat.cast_le.mpr (h2.trans hu)))
  exact mul_le_mul ht (hr b hw.sorted le_rfl (d*s)
    (Nat.mul_pos hd h1) ((Nat.mul_le_mul_left d h2).trans hd')) (abs_nonneg _)
    (by linarith [hw.high])

theorem income_error (hw : Window n a b) (hr : GoodRows n a b K) (hK : 0 ≤ K)
    (hu : u ≤ n) (hd : 1 ≤ d) (he : d ≤ a) (hd' : d*u ≤ a) :
    |income n a b u d - standard n a b u d| ≤
      ((u:ℝ)+2) * (Real.log n * K) := by
  have ht : Real.log d ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hd : (0:ℝ) < d)
      (Nat.cast_le.mpr (he.trans (hw.sorted.trans hw.ab.2.2)))
  have h0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  rw [income_eq,standard,correction,mul_add,← sub_sub, sub_sub_sub_comm,
    sub_sub_sub_comm (AP n (samples a b) (gapWeight n) d),mul_left_comm (expected a b)
      (Real.log d),← mul_sub (Real.log d)]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (gap_ap hw hr hK hd he)
    ?_)) (correction_error hw hr hu hd hd')).trans
    (le_of_eq (show _ + Real.log n * K + _ = _ by ring))
  rw [abs_mul,abs_of_nonneg h0]
  exact mul_le_mul ht (hr b hw.sorted le_rfl d hd he) (abs_nonneg _) (by linarith)

#print axioms income_eq
#print axioms correction_error
#print axioms income_error

end ZwsAudit.Balance
end
