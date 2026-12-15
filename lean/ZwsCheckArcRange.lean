import ZwsCheckArcSplit
import ZwsCheckClean

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.Moebius

theorem log_range (a : 2 ≤ X) (b : 2 ≤ Real.log X) (c : X ≤ n) (d : n ≤ 2*X) :
    Real.log X ≤ Real.log n ∧ Real.log n ≤ (Real.log X)^2 ∧
    Real.log (Real.log n) ≤ 2 * Real.log (Real.log X) := by
  have h := Real.log_le_log (show 0 < (X:ℝ) by exact_mod_cast (by omega : 0<X))
    (show (X:ℝ) ≤ n by exact_mod_cast c)
  have k : n ≤ X^2 := d.trans (by nlinarith)
  have h' : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast k
  have e := Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast (by omega : 0<n)) h'
  rw [Real.log_pow] at e
  push_cast at e
  have g : Real.log n ≤ (Real.log X)^2 := by nlinarith
  have w := Real.log_le_log (show 0 < Real.log n by linarith) g
  rw [Real.log_pow] at w
  push_cast at w
  exact ⟨h,g,w⟩

def budget := 4 * (11 + baseCost)

theorem budget_pos : 0 < budget := by
  have := base_nonneg
  unfold budget
  positivity

theorem cost_range (a : 2 ≤ X) (b : 2 ≤ Real.log X) (l : 1 ≤ Real.log (Real.log X))
    (c : X ≤ n) (d : n ≤ 2*X) :
    ceilingCost n ≤ budget * Real.log (Real.log X) * singularSeries n := by
  have g := (log_range a b c d).2.2
  have z : 4*(1+localCost n) ≤ budget * Real.log (Real.log X) := by
    unfold localCost budget
    linarith only [g,l,mul_le_mul_of_nonneg_left l base_nonneg]
  exact (show ceilingCost n = 4*(1+localCost n)*singularSeries n by unfold ceilingCost;ring).trans_le
    (mul_le_mul_of_nonneg_right z (singularSeries_pos n).le)

theorem cost_cut {B : ℕ} (a : 2 ≤ X) (b : 2 ≤ Real.log X)
    (l : 1 ≤ Real.log (Real.log X)) (c : X ≤ n) (d : n ≤ 2*X)
    (u : 1 ≤ B) (m₀ : Real.log X ^ B ≤ M)
    {ε : ℝ} (e : 0 < ε) (f : 2*budget/ε ≤ B) :
    (X/Real.log M)*ceilingCost n ≤ (ε/2) * singularSeries n * X := by
  have l₁ : 1 ≤ Real.log X := by linarith
  have l₀ : 0 < Real.log X := by linarith
  have v := Real.log_le_log (pow_pos l₀ B) m₀
  rw [Real.log_pow] at v
  have hb : 0 < (B:ℝ) := by exact_mod_cast u
  have y := zero_lt_one.trans_le l
  have z := (mul_pos hb y).trans_le v
  have h : budget * Real.log (Real.log X) ≤ ε/2 * Real.log M := by
    rw [div_le_iff₀ e] at f
    linarith only [mul_le_mul_of_nonneg_right f y.le,mul_le_mul_of_nonneg_left v e.le]
  calc
    _ ≤ (X/Real.log M) * (budget * Real.log (Real.log X) * singularSeries n) :=
      mul_le_mul_of_nonneg_left (cost_range a b l c d) (by positivity)
    _ ≤ (X/Real.log M) * (ε/2 * Real.log M * singularSeries n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (singularSeries_pos n).le) (by positivity)
    _ = _ := by field_simp

theorem subarc (hx : 0 < X) (hy : X ≤ Y) (hM : 0 < M) (hq : 0 < q) (a : ℤ) :
    majorArc q a ((Y:ℝ)/M) ⊆ majorArc q a ((X:ℝ)/M) := by
  have h : 1 / ((q:ℝ)*((Y:ℝ)/M)) ≤ 1 / ((q:ℝ)*((X:ℝ)/M)) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  exact Set.Icc_subset_Icc (by linarith) (by linarith)

theorem log_geometry (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, (M:ℝ) ≤ Real.log X ^ A → 2*(M:ℝ)^2 ≤ X := by
  filter_upwards [log_small (2*A) 2,eventually_ge_atTop (1:ℕ)] with X u hx M hm
  have h : (M:ℝ)^2 ≤ Real.log X ^ (2*A) := by rw [mul_comm 2 A,pow_mul];gcongr
  have e : (1:ℝ) ≤ X := by exact_mod_cast hx
  have z : Real.sqrt X ≤ (X:ℝ) := by
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans (u.trans z)

#print axioms cost_cut
#print axioms subarc
#print axioms log_geometry

end ZwsAudit.Arc
end
