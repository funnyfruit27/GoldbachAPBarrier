import ZwsCheckStripNorm

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem unit_small (i : ℕ) (C : ℝ) (he : 0 < ε) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j → ∀ᶠ n : ℕ in atTop,
      unitRate C (cut n i) (cut n j) ≤ ε := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (4*(2:ℝ)^(i+1)/ε) (by norm_num : (1:ℝ)<2)
  refine ⟨max 2 s,le_max_left ..,?_⟩
  intro j hj
  have hj1 : 4*(2:ℝ)^(i+1) ≤ ε * 2^j := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (hs.le.trans
      (pow_le_pow_right₀ (by norm_num) (by omega : s ≤ j)))
  have hx := logNatTop.eventually (eventually_ge_atTop (2*C*(2:ℝ)^(i+1)/ε))
  filter_upwards [hx,cut_large i 0 4,cut_large j 0 1,eventually_ge_atTop 2] with n h hv hw hn
  simp only [pow_zero,mul_one] at hv hw
  have hz : 4 ≤ cut n i := by exact_mod_cast hv
  have hr : 1 ≤ cut n j := by exact_mod_cast hw
  have hl := log_pos (show (1:ℝ) < cut n i by exact_mod_cast (by omega : 1 < cut n i))
  have h1 := (div_le_iff₀ hl).mp (log_ratio (by omega : 1 ≤ n) hz)
  have h2 := (div_le_iff₀ he).mp h
  have h3 : 2*C ≤ ε*log (cut n i) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(i+1) by positivity)
    linarith only [h2,mul_le_mul_of_nonneg_left h1 he.le]
  have h4 : (2:ℝ)^j * log (cut n j) ≤ log n := by
    have h5 := Real.log_le_log (by positivity : 0 < (cut n j:ℝ)^(2^j:ℕ))
      (show (cut n j:ℝ)^(2^j:ℕ) ≤ n by exact_mod_cast (brackets n j).1)
    rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at h5
    exact h5
  have h6 : 4*log (cut n j) ≤ ε * log (cut n i) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(i+1) by positivity)
    linarith only [mul_le_mul_of_nonneg_right hj1 (log_nn (cut n j)),
      mul_le_mul_of_nonneg_left (h4.trans h1) he.le]
  rw [unitRate,div_le_iff₀ hl]
  linarith only [h3,h6]

#print axioms unit_small

end ZwsAudit.Strip
end
