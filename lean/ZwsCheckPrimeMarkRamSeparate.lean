import ZwsCheckPrimeMarkRamTail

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

theorem ram_separate {ι κ : Type} (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (P : DivForm ι) (R : DivForm κ),
      Prepared n P → Prepared n R →
      |P.dual R n - sigma n * (P.avg * R.avg)| ≤ ε / log n ^ A := by
  filter_upwards [eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 1),
    dilution,log_dilution (51 + lossLevel 13) A (majorFactor 13) (half_pos he),
    ram_tail A (half_pos he)] with n hn hl hz hh ht ev P R hp hr
  have hy := (combine_trunc hp hr hn hz.1).trans ((major_bound hn hl 13).trans hh)
  have ha := le_of_mul_le_mul_left hy (dilation_pos n)
  refine (abs_sub_le _ (truncSigma n n * (P.avg * R.avg)) _).trans ?_
  rw [← sub_mul,abs_mul,abs_mul]
  have hc := mul_le_mul (hp.avg_bound hn) (hr.avg_bound hn) (abs_nonneg _) (ram_price_nn n)
  rw [← sq] at hc
  have hb := (mul_le_mul_of_nonneg_left hc (abs_nonneg (truncSigma n n - sigma n))).trans (ht ev)
  exact (add_le_add ha hb).trans_eq (by ring)

#print axioms ram_separate

end ZwsAudit.PrimeMark
end
