import ZwsCheckPrimeMarkLossCentre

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

lemma dyad_price (B : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n →
      sigma n*X/log X^(B+1) ≤ ε*logUnit n B := by
  filter_upwards [eventually_ge_atTop 2,logNatTop.eventually (eventually_ge_atTop (2^B/ε))]
    with X hx h n hn hu ev
  have hn0 : 0 < n := by omega
  have hs := zero_lt_one.trans_le (sigma_ge (hx.trans hn) ev)
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1<X) : (1:ℝ)<X)
  have hk := Real.log_pos (by exact_mod_cast (by omega : 1<n) : (1:ℝ)<n)
  have hp := Real.log_le_log (by positivity : (0:ℝ)<n)
    (by exact_mod_cast (show n ≤ X^2 by nlinarith) : (n:ℝ)≤(X:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hp
  have h2 := pow_le_pow_left₀ hk.le hp B
  rw [mul_pow] at h2
  rw [div_le_iff₀ he] at h
  have h3 : log n^B ≤ ε * log X^(B+1) :=
    h2.trans (by rw [pow_succ];linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log X^B)])
  rw [logUnit,capacityAt,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (X:ℝ) ≤ n) hs.le
  linarith only [mul_le_mul h4 h3 (by positivity) (by positivity)]

lemma center_official (hn : 2 ≤ n)
    (h : |(∑ p ∈ Windows.actualPairs n (start n) (stop n), log p * log (n-p:ℕ)) -
        sigma n * ((stop n-start n:ℕ):ℝ)| ≤ Z)
    (he : |opportunity n (start n) (stop n) - 1/4 * capacityAt n| ≤ Z)
    (hd : log n ^ 2 ≤ Z) :
    |centerDeficit n| ≤ 3*Z := by
  have ht := (loss_pair (a:=start n) (b:=stop n) (by unfold stop;omega)).trans hd
  rw [total_pair (by omega)] at ht
  rw [opportunity,Tune.length,Nat.card_Ioc,mul_comm] at he
  rw [centerDeficit,abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp h,abs_le.mp he]

#print axioms dyad_price
#print axioms center_official

end ZwsAudit.PrimeMark
end
