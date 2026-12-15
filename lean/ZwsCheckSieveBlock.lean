import ZwsCheckSieveCore
import Conjectures.Goldbach.FixedEvenBlockBonferroniBracketsAndLevel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {T : Finset ℕ} {a : ℕ → ℝ}

def density (a : ℕ → ℝ) (T : Finset ℕ) : ℝ := ∏ i ∈ T, (1 - a i)

def layer (a : ℕ → ℝ) (T : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ D ∈ powersetCard r T, ∏ i ∈ D, a i

theorem exp_guard (hx : 0 ≤ x) (hh : x ≤ 1/2) : Real.exp (-(2*x)) ≤ 1-x := by
  have hp : 0 < 1-x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have h : (1-x)⁻¹ ≤ 1 + 2*x := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  calc
    _ ≤ Real.exp (Real.log (1-x)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_log hp

theorem density_guard (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1/2)
    (hs : ∑ i ∈ T, a i ≤ 8) : Real.exp (-16) ≤ density a T := by
  unfold density
  calc
    _ ≤ Real.exp (∑ i ∈ T, -(2*a i)) := by
      rw [sum_neg_distrib, ← mul_sum]
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun i hi => exp_guard (ha i hi).1 (ha i hi).2)

theorem layer_guard (ha : ∀ i ∈ T, 0 ≤ a i) (hs : ∑ i ∈ T, a i ≤ 8) (r : ℕ) :
    2^r * layer a T r ≤ Real.exp 16 := by
  unfold layer
  calc
    _ = ∑ D ∈ powersetCard r T, ∏ i ∈ D, 2 * a i := by
      rw [mul_sum]
      refine sum_congr rfl fun D hD => ?_
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hD).2]
    _ ≤ ∑ D ∈ T.powerset, ∏ i ∈ D, 2 * a i := by
      refine sum_le_sum_of_subset_of_nonneg (fun D hD =>
        mem_powerset.mpr (mem_powersetCard.mp hD).1) ?_
      exact fun D hD _ => prod_nonneg fun i hi =>
        mul_nonneg (by norm_num) (ha i (mem_powerset.mp hD hi))
    _ = ∏ i ∈ T, (1 + 2*a i) := (prod_one_add (f := fun i => 2 * a i) T).symm
    _ ≤ ∏ i ∈ T, Real.exp (2*a i) := by
      refine prod_le_prod₀ (fun i hi => by have := ha i hi; positivity) fun i _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (by linarith)

theorem layer_relative (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1/2) (hs : ∑ i ∈ T, a i ≤ 8)
    (hr : density a T ≤ x) (r : ℕ) :
    layer a T r ≤ Real.exp 32 / 2^r * x := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 2^r), mul_comm]
  refine (layer_guard (fun i hi => (ha i hi).1) hs r).trans ?_
  calc
    _ = Real.exp 32 * Real.exp (-16) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left ((density_guard ha hs).trans hr) (Real.exp_pos _).le

#print axioms density_guard
#print axioms layer_guard
#print axioms layer_relative

end ZwsAudit.Sieve
end
