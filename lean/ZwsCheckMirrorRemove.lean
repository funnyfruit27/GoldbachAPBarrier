import ZwsCheckMirrorTrue

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem product_cost (h : band n f) (a : 1 ≤ n) (x : ℝ) :
    ‖joined n f x - productθ n f x‖ ≤ 693 * variation n f^2 * Real.sqrt n * n := by
  have t := response_bound (vanishes h a) x
  have d := response_bound (vanishes (band_dual h) a) x
  have r := wave_diff (vanishes h a) x
  have s := wave_diff (vanishes (band_dual h) a) x
  rw [dual_variation] at s d
  have v := variation_nn n f
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast a
  have y := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ n ∧ (n:ℝ) ≤ (n:ℝ)^2 by constructor <;> nlinarith)
  have b : ‖primeWave n f x‖ ≤ variation n f * (27*n) := by
    have c := norm_sub_rev (primeWave n f x) (response n f x)
    have p := norm_le_norm_sub_add (primeWave n f x) (response n f x)
    rw [c] at p
    linarith only [p,r,t,mul_le_mul_of_nonneg_left y v]
  unfold joined productθ
  rw [←sub_mul,norm_mul,norm_e,mul_one,
    show ∀ a b c d : ℂ, a*b-c*d=(a-c)*b+c*(b-d) from fun _ _ _ _ => by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul r d (norm_nonneg _) ((norm_nonneg _).trans r))
    (mul_le_mul b s (norm_nonneg _) ((norm_nonneg _).trans b))).trans_eq (by ring)

theorem major_change (h : band n f) (a : 1 ≤ n) (m₁ : 1 ≤ M) (g : 2*(M:ℝ)^2 ≤ n) :
    ‖primeMajor n M f - light n M f‖ ≤ 1386 * variation n f^2 * Real.sqrt n * (M:ℝ)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast a
  have mp : 0 < (M:ℝ) := by exact_mod_cast m₁
  let J := majorArcs M ((n:ℝ)/M)
  have b := shape m₁ g
  have j := majorArcs_subset_Icc b.1 b.2
  have x : IntegrableOn (joined n f) J :=
    (continuous_joined n f).continuousOn.integrableOn_Icc.mono_set j
  have y : IntegrableOn (productθ n f) J :=
    (continuous_theta n f).continuousOn.integrableOn_Icc.mono_set j
  have p := volume_majorArcs_le mp.le (div_pos np mp)
  have v : volume J < ⊤ := p.trans_lt ENNReal.ofReal_lt_top
  have u : volume.real J ≤ 2*M/((n:ℝ)/M) := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne p).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [norm_sub_rev,light,primeMajor,majorArcIntegral,majorArcIntegral,←integral_sub x y]
  refine (norm_setIntegral_le_of_norm_le_const v (fun t _ => product_cost h a t)).trans ?_
  exact (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by field_simp; ring)

theorem negligible (u : 0 < ε) (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ Real.log n ^ A →
    ∀ f : ℕ → ℂ, band n f → tame n C f →
    ‖primeMajor n M f - light n M f‖ ≤ ε * singularSeries n * power n f := by
  filter_upwards [log_small (2*A+C) (1386/ε),log_geometry A,eventually_ge_atTop (1:ℕ)]
    with n t g a M b r f h s
  have p := power_nn n f
  have np : 0 < (n:ℝ) := by exact_mod_cast a
  have w : (M:ℝ)^2 ≤ Real.log n^(2*A) := by rw [mul_comm 2 A,pow_mul];gcongr
  have l := Real.log_natCast_nonneg n
  rw [pow_add,div_mul_eq_mul_div,div_le_iff₀ u] at t
  refine (major_change h a b (g M r)).trans ?_
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr np)
  calc
    _ = 1386 * (M:ℝ)^2 * (variation n f ^2 * n) := by
      linear_combination (1386 * (M:ℝ)^2 * variation n f ^2) * Real.sq_sqrt np.le
    _ ≤ 1386 * Real.log n^(2*A) * (Real.log n^C * power n f) := by
      unfold tame at s
      gcongr
    _ = 1386 * (Real.log n^(2*A) * Real.log n^C) * power n f := by ring
    _ ≤ (Real.sqrt n * ε) * power n f := mul_le_mul_of_nonneg_right t p
    _ = (ε * power n f) * Real.sqrt n := by ring
    _ ≤ _ := by gcongr; exact le_mul_of_one_le_right u.le (singularSeries_lower n)

#print axioms major_change
#print axioms negligible

end ZwsAudit.Mirror
end
