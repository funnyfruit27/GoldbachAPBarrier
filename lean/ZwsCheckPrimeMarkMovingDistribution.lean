import ZwsCheckPrimeMarkMovingOmit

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

lemma three_errors {r x y z a b c d : ℝ} (hr : |r| ≤ a) (hu : |r-x| ≤ b)
    (hv : |x-y| ≤ c) (hw : |y-z| ≤ d) : |z| ≤ a+b+c+d := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hr,abs_le.mp hu,abs_le.mp hv,abs_le.mp hw]

theorem moving_test (g : Global) (k A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ i h, TestRange n i h k A →
    ∀ a b, Piece n a b → ∀ F w, Allowed n i k F → disk F w →
      |signedTest F w n (cleanCore n (cut n i) h a b)| ≤ ε * logUnit n A := by
  obtain ⟨C,hC,h⟩ := tail_uniform
  filter_upwards [ready_edges g (show 0 < eta k by unfold eta;positivity),
    eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop ((1+3*C+2*factorFee)/ε)),
    dyad_grows.eventually (eventually_ge_atTop 1),cut_ge_nat k 1,h,basic_cost (A+1) k]
    with n hh hn hL hε hs hB ht hb ev i r hr a b hw F w hf hd
  have hn' : 2 ≤ n := by omega
  obtain ⟨hc,_,hp⟩ := price_fit hr.1 hL hs
  have ha := limit_gate hc.1 hr.2.1
  have hu := hh ev (standard n) (standard_scale hn).ok a b hw
  have h1 := (bounded_cost ha hf hd hu).trans ((Sweep.payment hn hw hB hf).trans (hb ev))
  have h2 := signed_gate (ht ev) hc.1 hw r hf hd
  have h3 := signed_peak (ht ev) hc.1 a b r hf hd
  have h4 := test_omit hn hL hc.1 hw r hf hd
  have h5 := tail_log (A:=A+1) hL hn' ev hC.le hp
  have h6 := test_square_price (A:=A+1) hL hn' ev hp hr.2.2
  have h7 := logUnit_absorb he (zero_lt_one.trans_le hL) hε hn' ev A
  exact (three_errors h1 h2 h3 h4).trans (by linarith only [h5,h6,h7])

theorem moving_variation (g : Global) (k A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ i h, TestRange n i h k A →
    ∀ a b, Piece n a b → ∀ F, Allowed n i k F →
      Sweep.variation F n (cleanCore n (cut n i) h a b) (baseValue n (standard n)) ≤
        ε * logUnit n A := by
  filter_upwards [moving_test g k A he] with n ha ev i h hr a b hw F hf
  exact by_tests fun w hd => ha ev i h hr a b hw F w hf hd

#print axioms three_errors
#print axioms moving_test
#print axioms moving_variation

end ZwsAudit.PrimeMark
end
