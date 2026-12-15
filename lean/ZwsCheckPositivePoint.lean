import ZwsCheckPositiveProbe
import ZwsCheckPositiveCount

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem algebra {L X B V S E : ℝ} (h0 : 0 ≤ V) (h1 : V ≤ X)
    (hb : 0 ≤ L * B) (he : L * B ≤ 8192)
    (hs : 1 ≤ S) (hE : L^2 * E^2 ≤ X) :
    L^2 * (V*(8*B^2*S)+2*E^2) ≤ 540000000*S*X := by
  have hx := h0.trans h1
  have hs0 := zero_le_one.trans hs
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb he 2) (mul_nonneg h0 hs0)
  linarith only [hh,hE,mul_le_mul_of_nonneg_right h1 hs0,
    mul_le_mul_of_nonneg_right hs hx,hx]

theorem pointwise :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ slopes n,
      actualRow n r ≤ 540000000 * sigma n * ((n:ℝ) / r) := by
  filter_upwards [room,whole_window,probe_bound,
    gauge_limit.eventually (eventually_gt_atTop 1)] with n h hw' he hv
  intro ev r hr
  have hw := (hw' ev).1
  have ht := h hw
  have hz := ht.scale
  have hu : 1 ≤ long n := le_trans (by decide : 1 ≤ 2) ht.cutoff
  have ha : long n ≤ n/2 := ht.order.trans ((Nat.le_mul_of_pos_right _ hu).trans ht.fit)
  have hp (p) (h' : p ∈ probes n) : Nat.Prime p ∧ p ≤ long n ∧ p ≤ n/2 := by
    have h1 := pool_spec n p (probe_small hz.vpos h')
    have h2 := h1.1.trans (sep hz.vpos).1
    exact ⟨h1.2,h2,h2.trans ha⟩
  have hq (p) (h' : p ∈ probes n) : ltSum p ≤ Real.log (gauge n) :=
    Real.log_le_log (by exact_mod_cast (hp p h').1.pos)
      ((mem_head (Nat.cast_nonneg _)).mp h').1
  obtain ⟨hr',-,hh⟩ := slope_info hr
  have hs := sigma_ge (by have := hw.large; omega) ev
  have hh' : survives (probes n) r := fun _ hk => hh _ (probe_small hz.vpos hk)
  refine (point_count hw ev hr'.le hp (Real.log_pos hv) hq hh').trans ?_
  exact algebra (by unfold width; positivity) (width_le _ _ _ _ _)
    (mul_nonneg (Real.log_natCast_nonneg _) (base_nonnegative (fun p ht => (hp p ht).1))) he hs
    (level_loss hz.test hz.log hr)

#print axioms algebra
#print axioms pointwise

end ZwsAudit.Positive
end
