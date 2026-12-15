import ZwsCheckPrimeMarkMovingClean
import ZwsCheckDeletionScale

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

lemma logUnit_pos (hn : 2 ≤ n) (ev : Even n) (hl : 0 < log n) (A : ℕ) :
    0 < logUnit n A := by
  have hs := zero_lt_one.trans_le (sigma_ge hn ev)
  unfold logUnit capacityAt
  positivity

theorem absolute_rate (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - (opportunity n a b + sweepValue n a b)| ≤
        ε * ((n:ℝ) / log n ^ A) := by
  obtain ⟨c,hc,h⟩ := Deletion.sigma_bound
  filter_upwards [classical_rate g (A+1) (mul_pos he hc),h,
    logNatTop.eventually (eventually_gt_atTop 0)] with n ha hb hL ev a b hw
  have hu : c*sigma n ≤ log n := (hb ev).trans (Real.log_le_self hL.le)
  refine (ha ev a b hw).trans ?_
  rw [logUnit,pow_succ,capacityAt,div_mul_eq_div_div,← mul_div_assoc,div_le_iff₀ hL,
    ← mul_div_assoc,← mul_div_assoc ε,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε*n)]) (by positivity)

lemma endpoint_error (hn : 2 ≤ n) (ev : Even n) :
    |opportunity n (start n) (stop n) - 1/4 * capacityAt n| ≤ sigma n := by
  have hh : 4*Tune.length (start n) (stop n) ≤ (n:ℝ) + 4 := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show 4 * (stop n - start n) ≤ n + 4 by unfold Coupled.stop Coupled.start;omega)
  have ht : (n:ℝ) ≤ 4*Tune.length (start n) (stop n) + 4 := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show n ≤ 4 * (stop n - start n) + 4 by unfold Coupled.stop Coupled.start;omega)
  have hs := zero_le_one.trans (sigma_ge hn ev)
  rw [opportunity,capacityAt,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hh hs,mul_le_mul_of_nonneg_right ht hs]

lemma endpoint_rate (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |opportunity n (start n) (stop n) - 1/4 * capacityAt n| ≤ ε * logUnit n A := by
  filter_upwards [logs_small A (1/ε) (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hs hn hl ev
  rw [rpow_one,div_mul_eq_mul_div,one_mul,div_le_iff₀ he] at hs
  refine (endpoint_error hn ev).trans ?_
  rw [logUnit,capacityAt,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans (sigma_ge hn ev))]

def movingSignal (n y h : ℕ) :=
  1/4 * capacityAt n + coreSum n y h (start n) (stop n)

theorem mass_rate (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ y h, rangeChoice n y h A →
      |n*centralMass n - movingSignal n y h| ≤ ε * logUnit n A := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [uniform_clean g A hd,endpoint_rate A hd,eventually_ge_atTop 1]
    with n ha hb hn ev y h hr
  have ht := ha ev y h hr _ _ (full n)
  rw [errorAt,total_pair hn] at ht
  rw [movingSignal,abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp (hb ev)]

#print axioms logUnit_pos
#print axioms absolute_rate
#print axioms endpoint_error
#print axioms endpoint_rate
#print axioms mass_rate

end ZwsAudit.PrimeMark
end
