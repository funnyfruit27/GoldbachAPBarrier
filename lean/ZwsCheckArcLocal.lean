import ZwsCheckArcEuler
import ZwsCheckArcDivisors

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

/- Split the prime logarithmic cost at log n. Non-dividing primes have a
summable p^(-3/2) envelope, dividing primes are counted with a single log. -/
def background (p : ℕ) := 8 * (p:ℝ) ^ ((-3:ℝ)/2)
def baseCost := ∑' p : ℕ, background p
def localCost (n : ℕ) := 4 * Real.log (Real.log n) + 2 + baseCost

theorem bg_pos (p : ℕ) : 0 ≤ background p := by unfold background; positivity
theorem bg_sum : Summable background :=
  (Real.summable_nat_rpow.mpr (by norm_num : (-3:ℝ)/2 < -1)).mul_left 8
theorem base_nonneg : 0 ≤ baseCost := tsum_nonneg bg_pos

theorem weight_small (hp : p.Prime) (n : ℕ) : ram n p ≤ 2/p := by
  have g : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h : 0 < (p:ℝ)-1 := by linarith
  have s : 0 < (p:ℝ) := by linarith
  have e : 1/((p:ℝ)-1) ≤ 2/p := (div_le_div_iff₀ h s).mpr (by linarith)
  rw [ram,singularTermBinary_prime hp]
  split
  · rwa [abs_of_pos (one_div_pos.mpr h)]
  · rw [abs_neg,abs_of_pos (one_div_pos.mpr (pow_pos h 2))]
    exact (one_div_le_one_div_of_le h (by nlinarith)).trans e

theorem weight_regular (hp : p.Prime) (u : ¬p∣n) :
    Real.log p * ram n p ≤ background p := by
  have z : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have y : 0 < (p:ℝ) := by linarith
  have h : 0 < (p:ℝ)-1 := by linarith
  have w := Real.log_le_rpow_div y.le (by norm_num : (0:ℝ)<1/2)
  have g : 1/((p:ℝ)-1)^2 ≤ 4/(p:ℝ)^2 :=
    (div_le_div_iff₀ (pow_pos h _) (pow_pos y _)).mpr (by nlinarith)
  rw [ram,singularTermBinary_prime hp,ite_eq_right u,abs_neg,
    abs_of_pos (one_div_pos.mpr (pow_pos h 2))]
  refine (mul_le_mul w g (by positivity) (by positivity)).trans_eq ?_
  unfold background
  rw [show (-3:ℝ)/2 = 1/2-(2:ℕ) by norm_num,Real.rpow_sub y,Real.rpow_natCast]
  ring

theorem prime_cost (u : 1 ≤ n) (v : 1 ≤ Real.log n)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, Real.log p * ram n p ≤ localCost n := by
  let A := fun p : ℕ => (p:ℝ) ≤ Real.log n
  let B := fun p : ℕ => p ∣ n ∧ Real.log n < p
  let f := fun p : ℕ => Real.log p / p
  have hA : (∑ p ∈ S, if A p then f p else 0) ≤ 2*Real.log (Real.log n) := by
    rw [←sum_filter]
    exact prime_head v (fun p hp => ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hB : (∑ p ∈ S, if B p then f p else 0) ≤ 1 := by
    rw [←sum_filter]
    exact prime_tail v u (fun p hp => ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have h₀ : ∑ p ∈ S, background p ≤ baseCost := bg_sum.sum_le_tsum S (fun i _ => bg_pos i)
  calc
    _ ≤ ∑ p ∈ S, (2 * (if A p then f p else 0) +
        2 * (if B p then f p else 0) + background p) := by
      refine sum_le_sum fun p h => ?_
      have r := Real.log_natCast_nonneg p
      have a : Real.log p * ram n p ≤ 2*f p :=
        (mul_le_mul_of_nonneg_left (weight_small (hs p h) n) r).trans_eq (by unfold f;ring)
      have b : 0 ≤ f p := by unfold f; positivity
      by_cases g : A p
      · rw [ite_eq_left g]
        split <;> linarith only [a,b,bg_pos p]
      rw [ite_eq_right g]
      by_cases l : B p
      · rw [ite_eq_left l];linarith only [a,bg_pos p]
      rw [ite_eq_right l]
      simpa only [mul_zero,zero_add] using
        weight_regular (hs p h) (fun t => l ⟨t,lt_of_not_ge g⟩)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
      unfold localCost
      linarith only [hA,hB,h₀]

#print axioms weight_regular
#print axioms prime_cost

end ZwsAudit.Arc
end
