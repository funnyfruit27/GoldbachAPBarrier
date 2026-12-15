import ZwsCheckZeroUpper

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def side (n a b u : ℕ) := Balance.response n a b (pureTail u u mob)
def primeCost (n u : ℕ) := 2 * Real.sqrt n * Real.log n ^ 2 +
  16 * (n:ℝ) * Real.log n ^ 3 / Real.sqrt u

theorem observed_theta (n a b : ℕ) (f : ℕ → ℝ) :
    observed n a b theta f = Balance.response n a b f := by
  rw [observed,Balance.response,samples,sum_filter]
  exact sum_congr rfl fun p _ => by by_cases hp : p.Prime <;> simp [theta,hp,logWeight]

theorem both_exact (hu : 1 ≤ u) (hb : b+u < n) :
    observed n a b theta (Balance.both u u mob) =
      Balance.response n a b Λ + Balance.response n a b (tail u u mob) := by
  rw [observed_theta,Balance.response,Balance.response,Balance.response,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hv := mem_Ioc.mp (mem_filter.mp hp).1
  rw [Balance.split hu le_rfl (show first u mob from fun _ _ => rfl) (by omega : u < n-p),
    mul_add]

theorem tail_simple (hw : Window n a b) (hu : 1 ≤ u) (hub : u ≤ n) :
    |Balance.response n a b (tail u u mob) - side n a b u| ≤
      16 * (n:ℝ) * Real.log n ^ 3 / Real.sqrt u := by
  have hn : 1 ≤ n := by have := hw.large; omega
  have hl := Real.log_natCast_nonneg n
  have ht := weight_harmonic mob_le zero_le_one hn (by linarith [hw.high]) hub
  have he : 0 ≤ highTail n u := sum_nonneg fun _ _ => div_nonneg (excess_pos _) (Nat.cast_nonneg _)
  refine (tail_change hw u u mob).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)) (high_tail_bound hn hu) he (by positivity)) hl).trans ?_
  exact le_of_eq (by ring)

theorem prime_split (hw : Window n a b) (hu : 1 ≤ u) (hb : b+u<n) :
    |observed n a b theta (Balance.both u u mob) - (exactPairs n a b + side n a b u)| ≤
      primeCost n u := by
  have h1 := abs_le.mp (direct_bound hw)
  have h2 := abs_le.mp (tail_simple hw hu (by omega))
  rw [both_exact hu hb,exactPairs,primeCost,abs_le]
  constructor <;> linarith only [h1,h2]

def typeI (n u Q : ℕ) (K y : ℝ) :=
  3*(u:ℝ)^2 * Real.log n * wide Q K y + 4 * Real.log n ^ 3 * narrow n Q y + primeCost n u

theorem arithmetic_transfer (hw : Window n a b) (hz : Restrict n y) (hQ : 1 ≤ Q)
    (hr : GoodRows n a b K) (hK : 0 ≤ K) (hu : 1 ≤ u) (hdu : u*u ≤ a) (hb : b+u<n) :
    |exactPairs n a b + side n a b u - observed n a b (model n Q) (Balance.both u u mob)| ≤
      typeI n u Q K y := by
  have h1 := ap_budget hw hz hQ hr hK hu hdu
  have he : observed n a b (diff n Q) (Balance.both u u mob) =
      observed n a b theta (Balance.both u u mob) - observed n a b (model n Q) (Balance.both u u mob) := by
    simp only [observed,diff,sub_mul,sum_sub_distrib]
  rw [he,abs_le] at h1
  have h2 := abs_le.mp (prime_split hw hu hb)
  rw [typeI,abs_le]
  constructor <;> linarith only [h1,h2]

#print axioms prime_split
#print axioms arithmetic_transfer

end ZwsAudit.Zero
end
