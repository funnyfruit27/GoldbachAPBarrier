import ZwsCheckZeroCenter

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def typeII (n u Q : ℕ) (K y : ℝ) :=
  y * n * rowRate n u Q K y * (1 + Real.log n)

theorem batch_forms (hw : Window n a b) (hz : Restrict n y) (hQ : 1 ≤ Q) (hQu : Q ≤ u)
    (h : GoodTheta K) (hK : 0 ≤ K) (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    ∑ r ∈ Icc 1 (n/u), |profile u mob r| *
      |row n a b u r (model n Q) Λ - ideal n a b u r| ≤ typeII n u Q K y := by
  have hy := zero_le_one.trans hz.large
  have hg := rate_nn hK hy n u Q
  have he := inverse_sum hz.pos (Nat.div_le_self n u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ y * n * rowRate n u Q K y))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  exact form_rate hw (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 hz hQ hQu h hK hu hl

theorem model_total (hw : Window n a b) (hz : Restrict n y) (hQ : 1 ≤ Q) (hQu : Q ≤ u)
    (h : GoodTheta K) (hK : 0 ≤ K) (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    |observed n a b (model n Q) (Balance.both u u mob) - weightedMain n a b u| ≤
      typeII n u Q K y := by
  rw [full_exchange hw (by omega : 1 ≤ u),weightedMain,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (batch_forms hw hz hQ hQu h hK hu hl))
  exact sum_le_sum fun _ _ => by rw [← mul_sub,abs_mul]

theorem quantitative_center (hw : Window n a b) (hz : Restrict n y) (hQ : 1 ≤ Q)
    (hQu : Q ≤ u) (h : GoodTheta K) (hK : 0 ≤ K)
    (hr : GoodRows n a b H) (hh : 0 ≤ H) (hu : 2 ≤ u) (hl : 1 ≤ Real.log u)
    (hdu : u*u ≤ a) (hb : b+u<n) :
    |exactPairs n a b + centered n a b u - expected a b * goldbachBinarySingularSeries n| ≤
      typeI n u Q H y + typeII n u Q K y := by
  have hp : 1 ≤ u := by omega
  rw [centered_eq hw hp hb]
  exact (abs_sub_le _ _ _).trans (add_le_add (arithmetic_transfer hw hz hQ hr hh hp hdu hb)
    (model_total hw hz hQ hQu h hK hu hl))

#print axioms batch_forms
#print axioms model_total
#print axioms quantitative_center

end ZwsAudit.Zero
end
