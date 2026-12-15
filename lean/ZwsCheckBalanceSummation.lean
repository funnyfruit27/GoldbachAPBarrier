import ZwsCheckBalanceRow
import ZwsCheckBalanceAbel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def gaps (n a b : ℕ) := ∑ p ∈ Ioc a b, logGap n p
def gapWeight (n p : ℕ) := logGap n p * logWeight p
def rowError (n d p : ℕ) :=
  (if p.Prime ∧ d ∣ n-p then logWeight p else 0) - localMass n d

theorem plain (n a b d : ℕ) (hab : a ≤ b) :
    (∑ p ∈ Ioc a b, rowError n d p) =
      AP n (samples a b) logWeight d - expected a b * localMass n d := by
  rw [AP,samples,sum_filter,sum_filter]
  simp only [rowError,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,
    Nat.cast_sub hab,expected]
  congr 1
  exact sum_congr rfl fun p _ => by split_ifs <;> tauto

theorem weighed (n a b d : ℕ) :
    (∑ p ∈ Ioc a b, logGap n p * rowError n d p) =
      AP n (samples a b) (gapWeight n) d - gaps n a b * localMass n d := by
  rw [AP,samples,sum_filter,sum_filter,gaps,sum_mul]
  simp only [rowError,mul_sub,sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime <;> by_cases k : d ∣ n-p <;> simp [h,k,gapWeight]

theorem gap_ap (hw : Window n a b) (h : GoodRows n a b K) (hK : 0 ≤ K)
    (hl : 1 ≤ d) (hu : d ≤ a) :
    |AP n (samples a b) (gapWeight n) d - gaps n a b * localMass n d| ≤
      Real.log n * K := by
  rw [← weighed]
  have ht (j : ℕ) (hi : a ≤ j) (hj : j ≤ b) :
      |∑ p ∈ Ioc a j, rowError n d p| ≤ K := by
    rw [plain n a j d hi]
    exact h j hi hj d hl hu
  exact (diminishing hw.sorted (fun _ _ _ hij hj => gap_anti hw hij hj)
    (gap_range hw le_rfl).1 ht).trans
    (mul_le_mul_of_nonneg_right (gap_range hw hw.sorted).2 hK)

#print axioms plain
#print axioms weighed
#print axioms gap_ap

end ZwsAudit.Balance
end
