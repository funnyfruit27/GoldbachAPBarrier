import ZwsCheckPositiveSift

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem count_bound {L S E V Z P U : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hV : 0 ≤ V)
    (hc : L * V ≤ 2048 * S)
    (hp : |P - E * V| ≤ 2*budget 40*(E*V) + Z)
    (hu : U - P ≤ 4*budget 40*(E*V) + 2*Z) :
    L*P ≤ 2049*E*S + L*Z ∧ L*(U-P) ≤ (9/100000)*E*S + 2*L*Z := by
  have ht := mul_le_mul_of_nonneg_right budget40 (by positivity : 0 ≤ E*V)
  have hs := mul_le_mul_of_nonneg_left hc hE
  have h0 := mul_nonneg hE hS
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hL
  have h2 := mul_le_mul_of_nonneg_left hu hL
  have h3 := mul_le_mul_of_nonneg_left ht hL
  constructor <;> linarith only [hs,h0,h1,h2,h3]

theorem vle (n : ℕ) (ev : Even n) : 0 ≤ massV n := by
  unfold massV Sieve.density
  exact prod_nonneg fun p hp =>
    sub_nonneg.mpr ((mass_bounds ev (pool_spec n p hp).2).2.1.trans (by norm_num))

theorem estimates (hw : Window n a b) (ev : Even n) (hv : 1 ≤ gauge n)
    (hs : (1:ℝ) < small n) (hd : depthCut n ≤ a) (he : 0 ≤ x)
    (hr : GoodRows n a b x) (hE : Real.log n * depthCut n * x ≤ ε*n)
    (hV : Real.log n * massV n ≤ 2048 * sigma n) :
    ∃ J : Finset (Finset ℕ), (∀ S ∈ J, S ⊆ pool n) ∧ (∀ S ∈ J, modulus S ≤ depthCut n) ∧
      (∀ r, Sieve.density (flag r) (pool n) ≤ alt J (flag r)) ∧
      Real.log n * picked n a b ≤ 2049 * (expected a b * sigma n) + ε*n ∧
      Real.log n * (counted n a b J - picked n a b) ≤
        (9/100000)*(expected a b * sigma n) + 2*(ε*n) := by
  obtain ⟨J,hJ,hJ',hc,hp,hu⟩ := upper_choice hw ev hv hs hd he hr
  have hh : 0 ≤ sigma n := by rw [sigma_eq]; exact (singularSeries_pos n).le
  have hx : 0 ≤ expected a b := sub_nonneg.mpr (Nat.cast_le.mpr hw.sorted)
  rw [mul_assoc (2:ℝ) (depthCut n:ℝ) x] at hu
  obtain ⟨h1,h2⟩ := count_bound (Real.log_natCast_nonneg n) hh hx (vle n ev) hV hp hu
  exact ⟨J,hJ,hJ',hc,by linarith only [h1,hE],by linarith only [h2,hE]⟩

#print axioms count_bound
#print axioms estimates

end ZwsAudit.Positive
end
