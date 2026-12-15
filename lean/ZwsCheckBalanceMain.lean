import ZwsCheckBalanceColumn

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def response (n a b : ℕ) (f : ℕ → ℝ) := ∑ p ∈ samples a b, logWeight p * f (n-p)
def levelSum (D : ℕ) (w H : ℕ → ℝ) := ∑ d ∈ Icc 1 D, w d * H d
def calibrated (n u D : ℕ) (w : ℕ → ℝ) : Prop :=
  first u w ∧ levelSum D w (localMass n) = 0 ∧ levelSum D w (correction n u) = -1
def weightNorm (D : ℕ) (w : ℕ → ℝ) := ∑ d ∈ Icc 1 D, |w d|

theorem observation (hw : Window n a b) (u D : ℕ) (w : ℕ → ℝ) :
    response n a b (both u D w) = levelSum D w (income n a b u) := by
  have hx (p) (hp : p ∈ samples a b) :
      logWeight p * both u D w (n-p) =
        ∑ d ∈ Icc 1 D, w d * (logWeight p * column (n-p) d u) := by
    have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have := hw.upper
    have := hw.large
    rw [switch (by omega : 0 < n-p),mul_sum]
    exact sum_congr rfl fun d _ => mul_left_comm _ _ _
  rw [response,sum_congr rfl hx,sum_comm,levelSum]
  exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm

theorem expected_eq (h : calibrated n u D w) (a b : ℕ) :
    levelSum D w (standard n a b u) = expected a b := by
  have hs : levelSum D w (standard n a b u) =
      gaps n a b * levelSum D w (localMass n) - expected a b *
        levelSum D w (correction n u) := by
    rw [levelSum,levelSum,levelSum,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by unfold standard; ring
  rw [hs,h.2.1,h.2.2]
  ring

theorem observed_split (hw : Window n a b) (h : calibrated n u D w) (hu : 1 ≤ u)
    (hd : u ≤ D) (hb : b+u < n) :
    levelSum D w (income n a b u) = response n a b Λ + response n a b (tail u D w) := by
  rw [← observation hw,response,response,response,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have := (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [split hu hd h.1 (by omega : u < n-p),mul_add]

theorem basic_bound (hw : Window n a b) (hr : GoodRows n a b K) (hK : 0 ≤ K)
    (h : calibrated n u D w) (hu : 1 ≤ u) (hd : u ≤ D) (hl : D*u ≤ a) (hb : b+u < n) :
    |response n a b Λ + response n a b (tail u D w) - expected a b| ≤
      weightNorm D w * (((u:ℝ)+2) * (Real.log n * K)) := by
  rw [← observed_split hw h hu hd hb,← expected_eq h a b,levelSum,levelSum,weightNorm,sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hD => ?_)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hD
  have hx := (Nat.mul_le_mul_right u h2).trans hl
  have hy := (Nat.le_mul_of_pos_right d hu).trans hx
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (income_error hw hr hK (by omega) h1 hy hx) (abs_nonneg _)

#print axioms observation
#print axioms expected_eq
#print axioms observed_split
#print axioms basic_bound

end ZwsAudit.Balance
end
