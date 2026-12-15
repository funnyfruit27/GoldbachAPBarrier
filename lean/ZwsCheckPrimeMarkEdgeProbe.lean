import ZwsCheckPrimeMarkEdgePay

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

theorem weighted_probe (g : Global) (ha : α < 1/4) (hb : β < 1/2)
    (A B s t : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E, D ≤ powerAt n α → E ≤ powerAt n β →
    ∀ w, (∀ v ∈ focusBox D E, |w v| ≤ log n ^ B * markWeight s t v) →
      broadBound n (boxProbe n D E w) (ε * logUnit n A) := by
  let j := 4+2^(s+s+2+(t+t+1))
  let M := A+1+j
  let R := B+B+M
  let C := 132*logScale^j
  filter_upwards [divisor_rectangle g ha hb (A+R) (half_pos he),
    logNatTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop (C/(ε/2)))] with n ht hl hn hc ev D E hd hv w hw a b h
  have hu := gross_price hn hl ev h (s+s) (t+t) A (focusBox D E)
  have hL : 0 < log n := by linarith
  have hp := logUnit_absorb (half_pos he) hL hc (by omega) ev A
  have hh : log n ^ R * divisorCost n a b D E ≤ ε/2 * logUnit n A := by
    refine (mul_le_mul_of_nonneg_left ((mixed_monotone hd hv n a b).trans (ht ev a b h))
      (by positivity : 0 ≤ log n^R)).trans_eq ?_
    rw [logUnit,logUnit,pow_add _ A R]
    field_simp
  exact (large_price hL M hw a b).trans ((add_le_add hh (hu.trans hp)).trans_eq (by ring))

lemma broadBound.powers {f : ℕ → ℝ} (hf : broadBound n f C) (s t : ℕ) :
    broadBound n (fun p => f p * invLog p ^ s * invLog (n-p) ^ t) (2*C) := by
  have h1 := hf.descend (u:=fun p => invLog p ^ s)
    (fun _ _ h => pow_le_pow_left₀ (invLog_nn _) (invLog_down h) _)
    (fun _ => pow_nonneg (invLog_nn _) _) (fun _ => pow_le_one₀ (invLog_nn _) (invLog_le _))
  exact h1.ascend (fun _ _ h => pow_le_pow_left₀ (invLog_nn _)
      (invLog_down (Nat.sub_le_sub_left h n)) _)
    (fun _ => pow_nonneg (invLog_nn _) _) (fun _ => pow_le_one₀ (invLog_nn _) (invLog_le _))

#print axioms weighted_probe
#print axioms broadBound

end ZwsAudit.PrimeMark
end
