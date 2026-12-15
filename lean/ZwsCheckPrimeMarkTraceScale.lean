import ZwsCheckPrimeMarkTraceSlack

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

def rootLog (n : ℕ) := √(log n)
def balanceCut (n : ℕ) := ⌊√(n:ℝ)/(rootLog n)^3⌋₊
def balanceScale (n : ℕ) := √(n:ℝ) * rootLog n ^ 3

lemma rootLog_one (hl : 1 ≤ log n) : 1 ≤ rootLog n := by
  simpa [rootLog] using Real.sqrt_le_sqrt hl

lemma rootLog_sq (hl : 1 ≤ log n) : rootLog n ^ 2 = log n := by
  exact Real.sq_sqrt (by linarith)

lemma scale_err (hl : 1 ≤ log n) : balanceScale n * rootLog n = apErr n := by
  rw [balanceScale,apErr,←rootLog_sq hl]
  ring

lemma rootLog_top : Tendsto rootLog atTop atTop :=
  Real.tendsto_sqrt_atTop.comp logNatTop

structure BalancedCut (n D : ℕ) : Prop where
  frame : frameAt n
  pos : 1 ≤ D
  big : (n:ℝ)^(1/4:ℝ) ≤ D
  low : √(n:ℝ) ≤ 2*D*rootLog n^3
  high : (D:ℝ)*rootLog n^3 ≤ √(n:ℝ)

lemma ready_cut (h : frameAt n) (hc : 2*log n^2 ≤ (n:ℝ)^(1/4:ℝ)) :
    BalancedCut n (balanceCut n) := by
  have hn : 1 ≤ n := by have := h.large;omega
  have ht : 1 ≤ log n := by linarith only [h.high]
  have hr := rootLog_one ht
  have hp := zero_lt_one.trans_le hr
  have hz : 1 ≤ (n:ℝ)^(1/4:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hu : rootLog n^3 ≤ log n^2 := by
    rw [← rootLog_sq ht,←pow_mul]
    exact pow_le_pow_right₀ hr (by decide)
  have ha : 2 * (n:ℝ)^(1/4:ℝ) ≤ √(n:ℝ)/rootLog n^3 := by
    rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow,
      show (1/2:ℝ) = 1/4+1/4 by norm_num,Real.rpow_add (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (show 2 * rootLog n ^ 3 ≤ (n:ℝ)^(1/4:ℝ) by linarith only [hu,hc]) (by positivity :
        0 ≤ (n:ℝ)^(1/4:ℝ))]
  have hd : √(n:ℝ)/rootLog n^3 < (balanceCut n:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (n:ℝ)^(1/4:ℝ) ≤ (balanceCut n:ℝ) := by linarith only [ha,hd,hz]
  refine ⟨h,by exact_mod_cast hz.trans hb,hb,?_,?_⟩
  · rw [←div_le_iff₀ (by positivity)]
    linarith only [hd,hz,hb]
  rw [←le_div_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma balance_eventually : ∀ᶠ n : ℕ in atTop, BalancedCut n (balanceCut n) := by
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8),
    logs_small 2 2 (by norm_num : (0:ℝ) < 1/4)] with n hn hl hc
  exact ready_cut ((Coupled.full n).frame hn hl) hc

#print axioms rootLog_one
#print axioms rootLog_sq
#print axioms scale_err
#print axioms rootLog_top
#print axioms ready_cut
#print axioms balance_eventually

end ZwsAudit.PrimeMark
end
