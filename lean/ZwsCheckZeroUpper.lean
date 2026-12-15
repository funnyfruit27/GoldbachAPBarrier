import ZwsCheckZeroOffsets

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem diff_basic (hw : Window n a b) (hr : Rows n a b w x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 1 ≤ u) (hD : u ≤ D) (hdu : D*u ≤ a)
    (hF : ∀ d, |F d| ≤ K) (hk : 0 ≤ K) :
    |observed n a b w (Balance.both u D F)| ≤
      K * (Real.log n * (D * (((u:ℝ)+2)*x) + ((3+Real.log n)*y)*(1+Real.log n))) := by
  have ha : D ≤ a := (Nat.le_mul_of_pos_right D hu).trans hdu
  have hD' := ha.trans (hw.sorted.trans hw.ab.2.2)
  have hn : 1 ≤ n := by have := hw.large; omega
  have hl := Real.log_natCast_nonneg n
  rw [raw_identity hw]
  have hh := sum_budget hn hD' (by positivity : 0 ≤ (3+Real.log n)*y) (((u:ℝ)+2)*x)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hl) hk))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  exact mul_le_mul (hF d) (gain_bound hw hr hx hy (hD.trans hD') h1
    (h2.trans ha) ((Nat.mul_le_mul_right u h2).trans hdu)) (abs_nonneg _) hk

theorem simple_cost (hw : Window n a b) (hr : Rows n a b w x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 1 ≤ u) (hdu : u*u ≤ a) :
    |observed n a b w (Balance.both u u mob)| ≤
      3*(u:ℝ)^2 * Real.log n * x + 4 * Real.log n ^ 3 * y := by
  have hl : 3 ≤ Real.log n := by linarith [hw.high]
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  refine (diff_basic hw hr hx hy hu le_rfl hdu mob_le zero_le_one).trans ?_
  have hl' := Real.log_natCast_nonneg n
  have hu'' : (u:ℝ)+2 ≤ 3*u := by linarith
  have hh : (3+Real.log n)*(1+Real.log n) ≤ 4 * Real.log n ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log n-3) hl']
  rw [one_mul,mul_add]
  refine add_le_add ?_ ?_
  · nlinarith only [mul_le_mul_of_nonneg_right hu'' (by positivity : 0 ≤ (u:ℝ)*Real.log n*x)]
  · nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Real.log n*y)]

theorem ap_budget (hw : Window n a b) (hz : Restrict n y) (hQ : 1 ≤ Q)
    (hr : GoodRows n a b K) (hK : 0 ≤ K) (hu : 1 ≤ u) (hdu : u*u ≤ a) :
    |observed n a b (diff n Q) (Balance.both u u mob)| ≤
      3*(u:ℝ)^2 * Real.log n * wide Q K y + 4 * Real.log n ^ 3 * narrow n Q y := by
  have hy := zero_le_one.trans hz.large
  exact simple_cost hw (good_diff hz hw hr hQ) (by unfold wide; positivity)
    (by unfold narrow; positivity) hu hdu

#print axioms diff_basic
#print axioms simple_cost
#print axioms ap_budget

end ZwsAudit.Zero
end
