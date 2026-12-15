import ZwsCheckMirrorRemove

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem weighted_prime (u : 0 < ε) (C : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    ∀ f : ℕ → ℂ, band n f → tame n C f →
      |-(primeMinor n (majorCut D n) f).re - (singularSeries n * power n f - primeFull n f)| ≤
        ε * singularSeries n * power n f := by
  have e : 0 < ε/2 := by positivity
  obtain ⟨B,hb⟩ := eventually_atTop.1 (all_profiles e)
  filter_upwards [eventually_ge_atTop (B+1+C)] with D d
  filter_upwards [hb B le_rfl (D+1) C,log_geometry (D+1),negligible e C (D+1),
      Sampling.log_nat_top.eventually (eventually_ge_atTop 2)] with n h g c l ev f v w
  obtain ⟨r,s⟩ := denom_bounds l D
  have l₁ : 1 ≤ Real.log n := by linarith
  have m : 1 ≤ denom D n := by exact_mod_cast (one_le_pow₀ l₁ (n:=D)).trans r
  have y := h ev _ ((pow_le_pow_right₀ l₁ d).trans r) s f v w
  have j := c _ m s f v w
  have t := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add j y)
  have q := (Complex.abs_re_le_norm _).trans t
  rw [Complex.sub_re,Complex.ofReal_re] at q
  have z := congrArg Complex.re (split_theta m (g _ s) f)
  rw [Complex.ofReal_re,Complex.add_re] at z
  unfold majorCut
  rw [show -(primeMinor n (denom D n) f).re - (singularSeries n * power n f - primeFull n f) =
    (primeMajor n (denom D n) f).re - singularSeries n * power n f by linarith only [z]]
  exact q.trans_eq (by ring)

def strong (n m D : ℕ) (b : ℝ) (z : Fin m → ℂ) : Prop :=
  b * singularSeries n * width n m * strength m z ≤
    -(primeMinor n (majorCut D n) (packet n m z)).re

theorem prime_directions (C : ℕ) (δ : ℝ) (u : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ Real.log n ^ C →
        5000*(ZwsAudit.k n:ℝ) * δ * (bad n m δ).card ≤ m ∧
        ∀ z : Fin m → ℂ, avoids n m δ z → strong n m D (1-δ-ε) z := by
  filter_upwards [weighted_prime u (2*C+1)] with D h
  filter_upwards [h,count_loss δ,size_m C,
    Sampling.log_nat_top.eventually (eventually_ge_atTop 64)] with n q c x l ev w m a r
  have b := x m r
  refine ⟨c w m a b,?_⟩
  intro z hz
  have y := (abs_le.mp (q ev _ (packet_support n m z) (tame_packet l a b r z))).1
  have t := (theta_whole n _).2.trans (exact_net hz)
  rw [power_packet] at y t
  unfold strong
  linarith only [t,y]

theorem prime_k :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      16 * ZwsAudit.k n ≤ n ∧
      ∀ z : Fin (ZwsAudit.k n) → ℂ, strong n (ZwsAudit.k n) D (999/1000) z := by
  filter_upwards [prime_directions 2 (1/2000) (by norm_num : (0:ℝ)<1/2000)] with D h
  filter_upwards [h,size_m 2,Sampling.log_nat_top.eventually (eventually_ge_atTop 1)]
    with n h g l ev w
  obtain ⟨a,b⟩ := size_k l
  obtain ⟨c,v⟩ := h ev w _ a b
  have t : bad n (ZwsAudit.k n) (1/2000) = ∅ := by
    by_contra e
    have d : (1:ℝ) ≤ (bad n (ZwsAudit.k n) (1/2000)).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    linarith only [c,kp n,mul_le_mul_of_nonneg_left d (kp n).le]
  refine ⟨g _ b,fun z => ?_⟩
  rw [show (999:ℝ)/1000=1-1/2000-1/2000 by norm_num]
  exact v z (by rw [avoids,t];simp)

#print axioms weighted_prime
#print axioms prime_directions
#print axioms prime_k

end ZwsAudit.Mirror
end
