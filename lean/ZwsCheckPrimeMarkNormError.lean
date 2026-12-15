import ZwsCheckPrimeMarkNormShort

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

local notation "τ" => Rougher.tau

lemma rare_mask (hw : RamWindow n D) (hl : 1 ≤ log n) (p : ℕ)
    (ht : dilation n ≤ n) :
    dilation n * |mixedNorm n D p - squareNorm n D p| ≤ 16 * ramEnv n ^ 41 := by
  let F := shortForm n D p
  let B := roughForm n D p
  have hf : Brief n F := short_brief hw p
  have hb : Brief n B := rough_brief hw p
  rw [mixedNorm,squareNorm,← DivForm.pair_avg,← DivForm.pair_avg]
  refine rare_compare (hf.product hb hl) (hb.product hb hl) (by have := hw.large;omega) ht ?_
  intro r hr
  have h1 := tau_nn r
  have h2 := ram_fee_nn n
  by_cases hs : num r ≤ sweepDepth n
  · have hg : B.evalAt r = F.evalAt r * (if beyond (tunedCut n) r then 1 else 0) := by
      rw [show B = F.pair (maskForm n) from rfl,DivForm.pair_eval,mask_value hw.zpos,
        binomial_small hr hs]
    rw [DivForm.pair_eval,DivForm.pair_eval,hg]
    have hh : (0:ℝ) ≤ 2 * ramFee n * τ r ^ 5 := by positivity
    by_cases hu : beyond (tunedCut n) r <;> simpa [hu,F] using hh
  have ha : dilation n ≤ τ r :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (lt_of_not_ge hs).le).trans (omega_tau hr)
  have hc := (abs_sub ((F.pair B).evalAt r) ((B.pair B).evalAt r)).trans
    (add_le_add (hf.point hb hl hr) (hb.point hb hl hr))
  exact (mul_le_mul ha hc (abs_nonneg _) h1).trans_eq (by ring)

theorem mask_rate (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), ∀ p ≤ n,
      |log p * mixedNorm n D p - log p * squareNorm n D p| ≤ ε / log n ^ A := by
  filter_upwards [ram_window ha,dilution,logNatTop.eventually (eventually_ge_atTop 1),
    log_dilution 42 A (16*(2*logScale)^41) he,eventually_ge_atTop 1]
    with n hw ht hl hh hn D hd p hp
  apply le_of_mul_le_mul_left _ (dilation_pos n)
  rw [← mul_sub,abs_mul,abs_of_nonneg (log_nn p),mul_left_comm]
  have hm := rare_mask (hw D hd) hl p (ht.1.trans ht.2)
  have h1 := log_nn n
  have h2 := mul_le_mul (log_order hp) hm (by exact mul_nonneg (dilation_pos n).le (abs_nonneg _)) h1
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (ram_one n))
    (ram_env_compare hn hl) 41) (by norm_num : (0:ℝ) ≤ 16)
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 h1).trans (le_trans ?_ hh))
  exact le_of_eq (by ring)

theorem mean_norm (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), ∀ p ≤ n, 1 ≤ log p →
      |meanAt n D p - (1-log p * squareNorm n D p)| ≤ ε / log n ^ A := by
  filter_upwards [ram_window ha,mask_rate ha A he] with n hw hm D hd p hp hl
  rw [mean_exact (hw D hd) hl,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hm D hd p hp

#print axioms rare_mask
#print axioms mask_rate
#print axioms mean_norm

end ZwsAudit.PrimeMark
end
