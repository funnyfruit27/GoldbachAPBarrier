import ZwsCheckBalanceRange
import ZwsCheckBalanceClean

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def primeSum (n a b u : ℕ) :=
  response n a b (pureTail u (8*u) (active n u))
def exactPairs (n a b : ℕ) := response n a b theta
def tol (n J : ℕ) := (n:ℝ) / Real.log n ^ J

theorem removal (h : Ready n u) (hw : Window n a b) :
    |response n a b (tail u (8*u) (active n u)) - primeSum n a b u| ≤
      13840 * (n:ℝ) * Real.log n ^ 11 / Real.sqrt u := by
  have hl : 1 ≤ Real.log n := by linarith [hw.high]
  have hp : 0 < Real.log n := by linarith
  have hn : 1 ≤ n := by have := hw.large; omega
  refine (tail_change hw u (8*u) (active n u)).trans ?_
  have he : 0 ≤ highTail n u := sum_nonneg fun _ _ => div_nonneg (excess_pos _) (Nat.cast_nonneg _)
  have hd := weight_harmonic h.size (by positivity) hn hl h.limit
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n))
    (high_tail_bound hn h.pos) he (by positivity)
  exact (mul_le_mul_of_nonneg_left ht hp.le).trans (le_of_eq (by ring))

theorem tail_tolerance (h : Allowed n u j) (hl : 4 ≤ Real.log n) :
    13840 * (n:ℝ) * Real.log n ^ 11 / Real.sqrt u ≤ 13840 * tol n (j+1) := by
  have hx : 0 < Real.log n := by linarith
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < Real.log n ^ (j+12)) h.1).trans ?_
  unfold tol
  rw [show j+12 = j+1+11 by omega,pow_add (Real.log n) (j+1)]
  exact le_of_eq (by field_simp)

theorem main_tolerance (h : Allowed n u j) (hl : 4 ≤ Real.log n) (hK : 0 ≤ K) :
    20760 * (u:ℝ)^2 * Real.log n ^ 9 * (K * apErr n) ≤ 20760 * K * tol n (j+1) := by
  have hx : 0 < Real.log n := by linarith
  unfold tol apErr
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = 20760 * K * Real.sqrt n * ((u:ℝ)^2 * Real.log n ^ (j+12)) := by
      rw [pow_add,pow_add]
      ring
    _ ≤ 20760 * K * Real.sqrt n * Real.sqrt n :=
      mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = _ := by rw [mul_assoc (20760*K),Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem direct_tolerance (h : 2 * Real.log n ^ (j+3) ≤ Real.sqrt n) (hl : 4 ≤ Real.log n) :
    2 * Real.sqrt n * Real.log n ^ 2 ≤ tol n (j+1) := by
  have hx : 0 < Real.log n := by linarith
  rw [tol,le_div_iff₀ (by positivity)]
  calc
    _ = Real.sqrt n * (2 * Real.log n ^ (j+3)) := by
      rw [pow_add,pow_add]
      ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)

#print axioms removal
#print axioms tail_tolerance
#print axioms main_tolerance
#print axioms direct_tolerance

end ZwsAudit.Balance
end
