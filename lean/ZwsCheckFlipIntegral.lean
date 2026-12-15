import ZwsCheckFlipArea

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem sector_cells (g : Global) (he : 0 < ε)
    (hd : 0 < δ) (hd' : 64*δ < ε*t) (j : ℕ)
    (ht : 0 < t) (hx : t < x) (hu : x ≤ 1/2) (hw : x-t ≤ (j+1:ℝ)*δ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      segment n t x < (area x - area t + ε*(x-t))*bench n := by
  have cell : ∀ s : ℝ, t < s → s ≤ 1/2 → s-t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n →
        segment n t s < (area s - area t + ε*(s-t))*bench n := by
    intro s hs hu' h
    exact segment_cap g ht hs.le hu' (fee_cell ht hs hu' he (by linarith))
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
    have h5 := segment_cap g (ht.trans h1) h2.le hu
      (fee_cell (ht.trans h1) h2 hu he (by
        have hh := hd'.trans (mul_lt_mul_of_pos_left h1 he)
        unfold s at *; linarith only [hh]))
    filter_upwards [h4,h5,eventually_ge_atTop 1] with n hn hn' hnn ev
    rw [← segment_join hnn h1.le h2.le]
    linarith only [hn ev,hn' ev]

theorem segment_integral (g : Global) (ht : 0 < t) (hx : t < x) (hu : x ≤ 1/2)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      segment n t x < (area x - area t + ε*(x-t))*bench n := by
  let δ := ε*t/128
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 64*δ < ε*t := by unfold δ; linarith only [mul_pos he ht]
  obtain ⟨j,hj⟩ := exists_nat_gt ((x-t)/δ)
  exact sector_cells g he hd hd' j ht hx hu (by linarith only [(div_lt_iff₀ hd).mp hj,hd])

theorem segment_half (g : Global) (ht : 0 < t) (hx : t < 1/2) (h : area (1/2) - area t < K) :
    ∀ᶠ n : ℕ in atTop, Even n → segment n t (1/2) < K*bench n := by
  have he := sub_pos.mpr h
  filter_upwards [segment_integral g ht hx le_rfl he,eventually_ge_atTop 72] with n hs hn ev
  refine (hs ev).trans_le (mul_le_mul_of_nonneg_right ?_ (Hinge.bench_pos hn ev).le)
  linarith only [mul_lt_mul_of_pos_left (by linarith : 1/2-t < 1) he]

#print axioms segment_integral
#print axioms segment_half

end ZwsAudit.Flip
end
