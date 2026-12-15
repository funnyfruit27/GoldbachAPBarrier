import ZwsCheckPositiveGeneral

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem mixed_cost (hQ : 1 ≤ Q) (K : ℝ) (n r : ℕ) :
    2 * Real.sqrt (n/r:ℕ) * Real.log n ^ 2 + (Q:ℝ)^3 * lineCost n r K ≤
      (Q:ℝ)^3 * lineCost n r (K+1) := by
  have he := one_le_pow₀ (by exact_mod_cast hQ : (1:ℝ) ≤ Q) (n:=3)
  unfold lineCost
  linarith only [mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ Real.sqrt (n/r:ℕ) * Real.log n ^ 2)]

theorem one_rate (hw : Window n a b) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hz : Restrict n y) (hQ : 1 ≤ Q) (hQu : Q ≤ u) (h : GoodTheta K) (hK : 0 ≤ K)
    (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) (hF : ∀ d, |F d| ≤ 1) (D : ℕ) :
    |profile D F r| * |difference n a b u r - Zero.row n a b u r (diff n Q) Λ| ≤
      y * (n:ℝ) * rowRate n u Q (K+1) y * (r:ℝ)⁻¹ := by
  have hy := zero_le_one.trans hz.large
  have hu' : 1 ≤ u := by omega
  have ht := one_form hw hr hh hz hQ hQu h hK hu hl
  have he := (abs_add_le _ _).trans (add_le_add (remove_powers hr hh hu' a b) ht)
  rw [← add_assoc] at he
  rw [diff_of_rows]
  refine (mul_le_mul (generic_profile hz hr hh hF D) (he.trans (add_le_add
    (mixed_cost hQ K n r) le_rfl)) (abs_nonneg _) hy).trans ?_
  unfold lineCost rowRate
  have hm := scaled_root hr hh hu'
  have hb := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ y * (Q:ℝ)^3 * (2*(K+1)+3) * Real.log n ^ 2)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

theorem total_rate (hw : Window n a b) (hz : Restrict n y)
    (hQ : 1 ≤ Q) (hQu : Q ≤ u) (h : GoodTheta K) (hK : 0 ≤ K)
    (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) (hF : ∀ d, |F d| ≤ 1) (D : ℕ) :
    |sumForm n a b u (profile D F) - observed n a b (diff n Q) (Balance.both u D F)| ≤
      typeII n u Q (K+1) y := by
  have hy := zero_le_one.trans hz.large
  have hg := rate_nn (by positivity : 0 ≤ K+1) hy n u Q
  have he := inverse_sum hz.pos (Nat.div_le_self n u)
  rw [sumForm,full_exchange hw (by omega : 1 ≤ u),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ y * n * rowRate n u Q (K+1) y)))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [← mul_sub,abs_mul]
  exact one_rate hw (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 hz hQ hQu h hK hu hl hF D

#print axioms one_rate
#print axioms total_rate

end ZwsAudit.Positive
end
