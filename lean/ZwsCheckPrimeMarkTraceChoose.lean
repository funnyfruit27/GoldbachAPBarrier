import ZwsCheckPrimeMarkTraceMainSize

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

lemma align_eventually (g : Global) :
    ∀ᶠ n : ℕ in atTop, ∀ D, BalancedCut n D →
      (n:ℝ)*log n/32 ≤ alignedValue n D := by
  obtain ⟨K,_,hh⟩ := theta_all g
  filter_upwards [hh,theta_budget K,logNatTop.eventually
    (eventually_ge_atTop (4*(levelPrice+1)))] with n ht hc hl D hd
  exact aligned_lower hd.frame hd.small.2 (hd.level hl)
    ht hc

lemma trace_target (h : BalancedCut n D)
    (ha : (n:ℝ)*log n/32 ≤ alignedValue n D)
    (hk : 0 ≤ C) (hp : |reflectedValue n (factor D)| ≤ C*((n:ℝ)*rootLog n))
    (hz : |Z| ≤ (n:ℝ)*rootLog n) :
    ∃ t : ℝ, |t| * rootLog n ≤ 32*(1+C) ∧ reflectedValue n (distort n D t) = Z := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by have := h.frame.large;omega : 0 < n)
  have hl : 1 ≤ log n := by linarith only [h.frame.high]
  have hy := rootLog_one hl
  have hr := rootLog_sq hl
  have hx : 0 < alignedValue n D := by
    exact (div_pos (mul_pos hn (zero_lt_one.trans_le hl)) (by norm_num)).trans_le ha
  refine ⟨(Z-reflectedValue n (factor D))/alignedValue n D,?_,?_⟩
  · rw [abs_div,abs_of_pos hx,div_mul_eq_mul_div,div_le_iff₀ hx]
    have h1 := mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hz hp))
      (zero_le_one.trans hy)
    refine h1.trans ?_
    rw [←hr] at ha
    linarith only [mul_le_mul_of_nonneg_left ha
      (show (0:ℝ) ≤ 1+C by linarith only [hk])]
  rw [distort_value h.frame,div_mul_cancel₀ _ hx.ne']
  ring

lemma balance_tolerance (h : BalancedCut n D) {t A : ℝ}
    (hk : 0 ≤ C) (ht : |t| * rootLog n ≤ A) :
    traceLoss n D + |t| * (C*apErr n + traceLoss n D) ≤
      (34 + A*(C+34))*balanceScale n := by
  have hl : 1 ≤ log n := by linarith only [h.frame.high]
  have hy := rootLog_one hl
  have h0 : 0 ≤ balanceScale n := by unfold balanceScale rootLog; positivity
  have h1 := h.save.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right h0 hy) (by norm_num : (0:ℝ) ≤ 34))
  rw [←scale_err hl]
  have h2 : C*(balanceScale n*rootLog n) + traceLoss n D ≤
      rootLog n*((C+34)*balanceScale n) := by linarith only [h1]
  have h3 : 0 ≤ (C+34)*balanceScale n := by positivity
  linarith only [h.save,mul_le_mul_of_nonneg_left h2 (abs_nonneg t),
    mul_le_mul_of_nonneg_right ht h3]

#print axioms align_eventually
#print axioms trace_target
#print axioms balance_tolerance

end ZwsAudit.PrimeMark
end
