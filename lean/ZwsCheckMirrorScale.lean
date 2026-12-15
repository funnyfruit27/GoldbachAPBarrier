import ZwsCheckMirrorSeries

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/-- A scale-invariant bound on the *combined* profile, in physical coordinates. -/
def tame (n C : ℕ) (f : ℕ → ℂ) : Prop :=
  variation n f^2 * n ≤ Real.log n ^ C * power n f

theorem cutoff (l : 2 ≤ Real.log n) (a : 1 ≤ B)
    (v : Real.log n ^ (B + 1 + C) ≤ M) (h : tame n C f) :
    2 ≤ denom B n ∧ denom B n ≤ M ∧
    variation n f ^2 * n * denom B n ≤ power n f * M := by
  have l₁ : 1 ≤ Real.log n := by linarith
  have e := denom_bounds l B
  have r : 2 ≤ (denom B n:ℝ) := l.trans ((le_self_pow₀ l₁ (by omega : B≠0)).trans e.1)
  have g : (denom B n:ℝ) * Real.log n ^ C ≤ M :=
    (mul_le_mul_of_nonneg_right e.2 (pow_nonneg (Real.log_natCast_nonneg _) C)).trans
      (by rw [←pow_add]; exact v)
  have b := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (denom B n)) (one_le_pow₀ l₁ (n:=C))
  refine ⟨by exact_mod_cast r,by exact_mod_cast b.trans g,?_⟩
  calc
    _ ≤ (Real.log n ^ C * power n f) * denom B n :=
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    _ = power n f * ((denom B n:ℝ) * Real.log n ^ C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left g (power_nn ..)

theorem local_allowance (l : 2 ≤ Real.log n) (a : 2 ≤ n)
    (ll : 1 ≤ Real.log (Real.log n)) (e : 0 < ε) (b : 2*budget/ε ≤ B)
    (u : 1 ≤ B) (f : ℕ → ℂ) :
    power n f / Real.log (denom B n) * ceilingCost n ≤ (ε/2) * singularSeries n * power n f := by
  have t := cost_cut a l ll le_rfl (show n ≤ 2*n by omega) u (denom_bounds l B).1 e b
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n))
  exact le_trans (show n*(power n f / Real.log (denom B n) * ceilingCost n) ≤ (n/Real.log (denom B n)*ceilingCost n) * power n f by exact le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right t (power_nn _ _)).trans_eq (by ring))

theorem global_allowance (l : 2 ≤ Real.log n) (e : 0 < ε) (s : 28/ε ≤ Real.log n)
    (h : tame n C f) (v : (M:ℝ) ≤ Real.log n ^ A) :
    14*(M:ℝ)^2 * variation n f ^2 * (n/Real.log n ^ (2*A+C+1)) ≤
      ε/2 * singularSeries n * power n f := by
  have p := power_nn n f
  have w := singularSeries_pos n
  have y := Real.log_natCast_nonneg n
  have L : 0 < Real.log n := by linarith
  have q : 14/Real.log n ≤ ε/2 := by
    rw [div_le_iff₀ e] at s
    rw [div_le_iff₀ L]
    linarith only [s]
  have h1 : (M:ℝ)^2 ≤ Real.log n^(2*A) := by rw [mul_comm 2 A,pow_mul];gcongr
  calc
    _ = 14*(M:ℝ)^2 * (variation n f ^2 * n) / Real.log n ^ (2*A+C+1) := by ring
    _ ≤ 14 * Real.log n ^ (2*A) * (Real.log n ^ C * power n f) / Real.log n ^ (2*A+C+1) := by
      unfold tame at h
      gcongr
    _ = 14/Real.log n * power n f := by rw [pow_succ,pow_add];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (q.trans (le_mul_of_one_le_right
      (by positivity) (singularSeries_lower n))) p

#print axioms cutoff
#print axioms local_allowance
#print axioms global_allowance

end ZwsAudit.Mirror
end
