import ZwsCheckSieveProgression
import ZwsCheckSieveExp

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ}

theorem tiny_modulus (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^A < (n:ℝ)/3 := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have ht := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht,
    eventually_gt_atTop 0] with n hn h0
  change (Real.log n)^(A:ℝ)/(n:ℝ)^(1:ℝ) < 1/3 at hn
  rw [Real.rpow_natCast,Real.rpow_one,div_lt_iff₀ (by exact_mod_cast h0 : (0:ℝ)<n)] at hn
  linarith

theorem nonreduced' (hw : Window n a b) (hx : (q:ℝ) < (n:ℝ)/3)
    (hc : ¬ n.Coprime q) (w : ℕ → ℝ) (hq : 1 ≤ q) : AP n (samples a b) w q = 0 := by
  have hqa : q < a := by
    have h : (n:ℝ) ≤ 2*a := by exact_mod_cast hw.lower
    exact_mod_cast (show (q:ℝ)<a by linarith)
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  obtain ⟨ht,hpr⟩ := mem_filter.mp hu
  have had := mem_Ioc.mp ht
  have he := (Nat.modEq_iff_dvd' (had.2.trans hw.ab.2.2)).mpr hv
  have hqp : q < p := hqa.trans had.1
  have he' := hpr.coprime_iff_not_dvd.mpr (fun hd => hqp.not_ge (Nat.le_of_dvd hq hd))
  exact (hc (show n.gcd q = 1 by rw [← he.gcd_eq]; exact he')).elim

theorem high_ap (A m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Window n a b →
    ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log n)^A →
    |AP n (samples a b) logWeight q - expected a b * localMass n q| ≤ K*n/Real.log n^m := by
  obtain ⟨K,hK,h⟩ := high_uniform A m
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [tiny_modulus A] with n hn
  intro a b hw q hq hx
  by_cases hc : n.Coprime q
  · have h1 (i : ℕ) (hu : a ≤ i) (hv : i ≤ b) :
        |thetaAP i q n - (i:ℝ)/q.totient| ≤ K*n/Real.log n^m := by
      obtain ⟨h2,h3,h4,h5⟩ := hw.endpoint hu hv
      exact h _ _ _ (by linarith [hw.high]) h2 h5 h4 h3 q n hq hx hc
    have h2 := h1 a le_rfl hw.sorted
    have h3 := h1 b hw.sorted le_rfl
    rw [interval_ap hw, localMass,ite_eq_left hc, expected, ← div_eq_mul_inv, sub_div]
    simp only [abs_le,div_eq_mul_inv] at h2 h3 ⊢
    constructor <;> linarith
  rw [nonreduced' hw (hx.trans_lt hn) hc _ hq,localMass,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
  exact div_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg _) _)

#print axioms tiny_modulus
#print axioms high_ap

end ZwsAudit.Sieve
end
