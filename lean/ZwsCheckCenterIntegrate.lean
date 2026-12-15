import ZwsCheckCenterTransfer

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

lemma local_bound (hz : Z ≤ 1) (ha : 0 ≤ α) (hb : β ≤ Z) (hab : α ≤ β)
    (h : ∀ t ∈ Set.Icc α β, |f t - L| ≤ C) :
    |∫ t in α..β, sweep Z t * (f t - L)| ≤ 6 * C * (β-α) := by
  have hh : ∀ t ∈ Set.uIoc α β, ‖sweep Z t * (f t - L)‖ ≤ 6*C := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht1 := ht.2.trans hb
    have ht2 := ha.trans ht.1.le
    rw [Real.norm_eq_abs,abs_mul,sweep,abs_of_nonneg (by linarith only [ht1] : 0 ≤ 6*(Z-t))]
    exact mul_le_mul (by linarith only [ht2,hz]) (h t ⟨ht.1.le,ht.2⟩) (abs_nonneg _) (by norm_num)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h1

lemma integrated (hf : Continuous f) (hz : Z ≤ 1) (ha : 0 < α) (hb : α ≤ Z)
    (hL : 0 ≤ L) (h : ∀ t ∈ Set.Icc (0:ℝ) Z, |f t - L| ≤ C * L)
    (h1 : ∀ t ∈ Set.Icc α Z, |f t - L| ≤ α * L) :
    |(∫ t in (0:ℝ)..Z, sweep Z t * f t) - 3*Z^2 * L| ≤ (6*C+6) * α * L := by
  have hc : Continuous (sweep Z) := by unfold sweep;fun_prop
  have hd : Continuous (fun t => sweep Z t * (f t - L)) := by fun_prop
  rw [← straight Z,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub
    ((show Continuous (fun t => sweep Z t * f t) from hc.mul hf).intervalIntegrable _ _)
    ((show Continuous (fun t => sweep Z t * L) from hc.mul continuous_const).intervalIntegrable _ _)]
  simp_rw [← mul_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable 0 α) (hd.intervalIntegrable _ _)]
  have hs := local_bound hz le_rfl hb ha.le
    (fun t ht => h t ⟨ht.1,ht.2.trans hb⟩)
  have ht := local_bound hz ha.le le_rfl hb h1
  refine (abs_add_le _ _).trans ((add_le_add hs ht).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (show Z-α ≤ 1 by linarith only [ha,hz]) (mul_nonneg ha.le hL)]

theorem average_limit (h : Prepared F) (hf : ∀ n, Continuous (F n))
    (hz : 0 < Z) (hu : Z < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |(∫ t in (0:ℝ)..Z, sweep Z t * F n t) - 3*Z^2 * bench n| ≤ ε * bench n := by
  obtain ⟨C,hC,hb⟩ := h
  let a := min Z (ε/(6*C+6))
  have ha : 0 < a := lt_min hz (by positivity)
  have h1 : (6*C+6)*a ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [hb a Z ha hu,eventually_ge_atTop 72] with n h2 hn ev
  have hh := (Hinge.bench_pos hn ev).le
  obtain ⟨h3,h4⟩ := h2 ev
  exact (integrated (hf n) (by linarith) ha (min_le_left _ _) hh h3 h4).trans
    (mul_le_mul_of_nonneg_right h1 hh)

#print axioms local_bound
#print axioms integrated
#print axioms average_limit

theorem fixed_peak (g : Global) (hz : 0 < Z) (hu : Z < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |Hinge.score n (n/2) (5*n/8) (peak Z) - 3*Z^2 * bench n| ≤ ε * bench n := by
  have hc (n : ℕ) : Continuous (hinge n) := by
    unfold hinge Hinge.score Balance.response Hinge.mark ramp
    fun_prop
  filter_upwards [average_limit (prepared g) hc hz hu he,
    logNatTop.eventually (eventually_gt_atTop 0)] with n h hl ev
  have h1 := h ev
  unfold hinge at h1
  rwa [integrate_score hl hz.le] at h1

#print axioms fixed_peak

end ZwsAudit.Center
end
