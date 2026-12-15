import ZwsCheckMirrorScore

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem size_k (l : 1 ≤ Real.log n) :
    1 ≤ ZwsAudit.k n ∧ (ZwsAudit.k n:ℝ) ≤ Real.log n^2 := by
  refine ⟨le_max_left _ _,?_⟩
  unfold ZwsAudit.k
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (one_le_pow₀ l) (Nat.floor_le (sq_nonneg _))

theorem tiny_threshold (n : ℕ) :
    threshold n ≤ singularSeries n / (90000 * ZwsAudit.k n) := by
  have a := kp n
  have s := singularSeries_pos n
  rw [threshold,sigma_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right mass_upper (mul_pos s a).le, mul_pos s a]

theorem tiny_sum :
    ∀ᶠ n : ℕ in atTop, centralMass n ≤ threshold n →
      weighted n (topEnd n) ≤ singularSeries n * n / (80000 * ZwsAudit.k n) := by
  filter_upwards [leakage_small 3, Sampling.log_nat_top.eventually (eventually_ge_atTop 720000),
    eventually_ge_atTop (1:ℕ)] with n s l a h
  have b := (central_bound (X:=topEnd n) a (by unfold topEnd;omega)).2
  have u := (size_k (by linarith : 1 ≤ Real.log n)).2
  have v := kp n
  have r := singularSeries_pos n
  have c : 720000*(ZwsAudit.k n:ℝ) ≤ Real.log n^3 := by
    linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (Real.log n)),u]
  have d : leakage n ≤ singularSeries n * n / (720000 * ZwsAudit.k n) :=
    s.trans (div_le_div₀ (by positivity)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (singularSeries_lower n)) (by positivity) c)
  exact b.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (h.trans (tiny_threshold n)) (Nat.cast_nonneg _)) d).trans_eq (by ring))

theorem size_m (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ Real.log n ^ C → 16*m ≤ n := by
  filter_upwards [log_small C 16,eventually_ge_atTop (1:ℕ)] with n h a m w
  have b : (1:ℝ) ≤ n := by exact_mod_cast a
  have z := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ n ∧ (n:ℝ) ≤ (n:ℝ)^2 by constructor <;> nlinarith)
  exact_mod_cast (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ)≤16)).trans (h.trans z)

#print axioms tiny_sum
#print axioms size_m

end ZwsAudit.Mirror
end
