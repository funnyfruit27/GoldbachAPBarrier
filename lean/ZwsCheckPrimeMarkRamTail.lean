import ZwsCheckPrimeMarkRamCombine

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

lemma Prepared.avg_bound (hp : Prepared n P) (hn : 1 ≤ n) : |P.avg| ≤ ramPrice n := by
  simpa [DivForm.first_one,Rougher.tau] using hp.ordinary hn (by norm_num : 0 < 1)

lemma ram_half (A : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      C * (n:ℝ) ^ ((1:ℝ)/2) * log n ^ A ≤ ε * n := by
  filter_upwards [logs_small A (C/ε) (by norm_num : (0:ℝ) < 1/2)] with n h
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at h
  have h1 := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) ((1:ℝ)/2)
  have ht := mul_le_mul_of_nonneg_right h h1
  rw [mul_right_comm _ ε,← Real.rpow_add' (by positivity) (by norm_num : (1:ℝ)/2+1/2 ≠ 0),
    show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one] at ht
  linarith only [ht]

lemma ram_tail (A : ℕ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, Even n →
    |truncSigma n n - sigma n| * ramPrice n ^ 2 ≤ ε / log n ^ A := by
  obtain ⟨K,hK,hk⟩ := Tune.series_bound (by norm_num : (0:ℝ)<1/2)
  let C := (8*(2*logScale)^25)^2
  filter_upwards [ram_half (50+A) (K*C) he,eventually_ge_atTop 1,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hh hn hl ev
  have hv : 0 < log n := zero_lt_one.trans_le hl
  have h1 : ramPrice n ^ 2 ≤ C * log n ^ 50 := by
    have hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (ram_one n)) (ram_env_compare hn hl) 25) (by norm_num : (0:ℝ) ≤ 8)
    exact (pow_le_pow_left₀ (ram_price_nn n) hr 2).trans_eq (by unfold C;ring)
  rw [le_div_iff₀ (by positivity : 0 < log n ^ A)]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
  refine le_trans ?_ hh
  rw [pow_add]
  have hf := mul_le_mul (hk hn ev hn le_rfl) h1 (sq_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ log n ^ A)]

#print axioms Prepared.avg_bound
#print axioms ram_half
#print axioms ram_tail

end ZwsAudit.PrimeMark
end
