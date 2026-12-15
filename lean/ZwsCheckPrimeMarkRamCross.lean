import ZwsCheckPrimeMarkRamModes
import ZwsCheckPrimeMarkRamLarge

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
variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

lemma product_switch {x y a b c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |a| ≤ 2*v) (hy : |y| ≤ v)
    (hx : c * |x-a| ≤ v) (hb : c * |y-b| ≤ v)
    {s : ℝ} (hs : |s| ≤ u) :
    c * |s*x*y - s*a*b| ≤ 3*u*v^2 := by
  have h1 := mul_le_mul hx hy (abs_nonneg _) hv
  have h2 := mul_le_mul hb ha (abs_nonneg _) hv
  have h3 : c * |x*y-a*b| ≤ 3*v^2 := by
    rw [show x*y-a*b = (x-a)*y+(y-b)*a by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hc).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [h1,h2]
  rw [mul_assoc,mul_assoc,← mul_sub,abs_mul,mul_left_comm]
  exact (mul_le_mul hs h3 (mul_nonneg hc (abs_nonneg _)) hu).trans_eq (by ring)

lemma ram_cross (hp : Prepared n P) (hr : Prepared n R) (hn : 1 ≤ n)
    (hz : dilation n ≤ n) (hq : 0 < q) :
    |Tune.ram n q * P.modeAt q * R.modeAt q -
      singularTermBinary q n * (P.avg * R.avg)| ≤
        3 * ramPrice n ^ 2 * (ramLoss n 13 q / modeGain n q) := by
  have ht := mode_gain_one n q
  have h0 : 0 < modeGain n q := by linarith
  rw [← mul_div_assoc,le_div_iff₀ h0,mul_comm _ (modeGain n q),binary_mode n hq,
    show Tune.ram n q * mainMode q * mainMode q * (P.avg * R.avg) =
      Tune.ram n q * (mainMode q * P.avg) * (mainMode q * R.avg) by ring]
  have hh := product_switch h0.le (mul_nonneg (tau_nn q) (Nat.cast_nonneg _)) (ram_bound_nn n q)
    (hp.model_bound hn hz hq) (hr.control hn hq) (hp.diff hn hz hq) (hr.diff hn hz hq)
    (ram_point n hq)
  refine hh.trans_eq ?_
  rw [ramBound,ramLoss]
  ring

#print axioms product_switch
#print axioms ram_cross

end ZwsAudit.PrimeMark
end
