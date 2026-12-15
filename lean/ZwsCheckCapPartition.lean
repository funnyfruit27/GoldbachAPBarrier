import ZwsCheckCapPrice
import ZwsCheckCapStrip

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem many_cells (g : Global) (hh : H < 1/2) (he : 0 < ε)
    (hd : 0 < δ) (hd' : 8*δ < ε*(1-2*H)^2) (j : ℕ)
    (ht : 0 < t) (hx : t < x) (hu : x ≤ H) (hw : x-t ≤ (j+1:ℝ)*δ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      strip n t x < (integralCost x - integralCost t + ε*(x-t))*bench n := by
  have cell : ∀ s : ℝ, t < s → s ≤ H → s-t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n →
        strip n t s < (integralCost s - integralCost t + ε*(s-t))*bench n := by
    intro s hs hu' h
    exact strip_cap g ht hs.le (hu'.trans_lt hh) (integral_cell hs hu' hh he (by linarith))
  induction j generalizing x with
  | zero => exact cell x hx hu (by simpa using hw)
  | succ j ih =>
    by_cases short : x-t ≤ δ
    · exact cell x hx hu short
    let s := x-δ
    have h1 : t < s := by unfold s; linarith
    have h2 : s < x := by unfold s; linarith
    have h3 : s-t ≤ (j+1:ℝ)*δ := by
      push_cast at hw
      unfold s
      linarith only [hw]
    have h4 := ih h1 (h2.le.trans hu) h3
    have h5 := strip_cap g (ht.trans h1) h2.le (hu.trans_lt hh)
      (integral_cell h2 hu hh he (by unfold s; linarith only [hd']))
    filter_upwards [h4,h5,eventually_ge_atTop 1] with n hn hn' hnn ev
    rw [← strip_join hnn h1.le h2.le]
    linarith only [hn ev,hn' ev]

theorem strip_integral (g : Global) (ht : 0 < t) (hx : t < x) (hu : x < 1/2)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      strip n t x < (integralCost x - integralCost t + ε*(x-t))*bench n := by
  let δ := ε*(1-2*x)^2/16
  have h : 0 < 1-2*x := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 8*δ < ε*(1-2*x)^2 := by unfold δ; linarith only [mul_pos he (sq_pos_of_pos h)]
  obtain ⟨j,hj⟩ := exists_nat_gt ((x-t)/δ)
  exact many_cells g hu he hd hd' j ht hx le_rfl
    (by linarith only [(div_lt_iff₀ hd).mp hj,hd])

theorem triple_integral (g : Global) (ht : 0 < t) (hx : t < x) (hv : Hinge.band x H) :
    ∀ᶠ n : ℕ in atTop, Even n →
      Hinge.prime3 n (n/2) (5*n/8) t x < integralCost x * bench n := by
  have h0 : x < 1/2 := by linarith only [hv.2.1,hv.2.2]
  have h1 := integral_pos ht (hx.trans h0)
  filter_upwards [strip_integral g ht hx h0 h1,whole_window,eventually_ge_atTop 72]
    with n hn hw hl ev
  refine (strip_contains (hw ev).1 hv t).trans_lt ((hn ev).trans_le ?_)
  apply mul_le_mul_of_nonneg_right _ (Hinge.bench_pos hl ev).le
  nlinarith only [mul_lt_mul_of_pos_left (by linarith : x-t<1) h1]

#print axioms many_cells
#print axioms strip_integral
#print axioms triple_integral

end ZwsAudit.Cap
end
