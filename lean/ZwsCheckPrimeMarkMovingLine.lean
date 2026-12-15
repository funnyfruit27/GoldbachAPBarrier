import ZwsCheckPrimeMarkMovingBudget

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

def lead : ℝ := ZwsAudit.mass / 32
def excess (n y h : ℕ) := movingSignal n y h - limitMass n
def trueExcess (n : ℕ) := (n:ℝ)*centralMass n - limitMass n

lemma lead_pos : 0 < lead := div_pos Sieve.positive_mass (by norm_num)

lemma level_identity (n : ℕ) :
    limitMass n = lead * capacityAt n / ZwsAudit.k n := by
  rw [limitMass,ZwsAudit.threshold,lead,capacityAt]
  ring

theorem level_asymptotic (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      lead * logUnit n 2 ≤ limitMass n ∧ limitMass n ≤ (lead+ε)*logUnit n 2 := by
  have hh := lead_pos
  filter_upwards [logNatTop.eventually (eventually_ge_atTop 64),
    logNatTop.eventually (eventually_ge_atTop (lead/ε)),eventually_ge_atTop 2]
    with n hl ha hn ev
  have hk : log n ≤ (ZwsAudit.k n:ℝ) := by
    rw [ZwsAudit.k,Nat.cast_max]
    apply le_max_of_le_right
    nlinarith only [Nat.lt_floor_add_one (log n ^ 2),hl]
  have hu := Zero.k_upper (by linarith only [hl] : 1 ≤ log n)
  have hp : 0 < (ZwsAudit.k n:ℝ) := by linarith only [hk,hl]
  have hs := capacity_nonneg hn ev
  have hv : lead*log n^2 ≤ (lead+ε)*ZwsAudit.k n := by
    have hx : log n^2 ≤ (ZwsAudit.k n:ℝ)+1 := by
      rw [ZwsAudit.k,Nat.cast_max]
      exact (Nat.lt_floor_add_one _).le.trans (by gcongr;exact le_max_right ..)
    linarith only [mul_le_mul_of_nonneg_left hx hh.le,(div_le_iff₀ he).mp (ha.trans hk)]
  rw [level_identity,logUnit,← mul_div_assoc,← mul_div_assoc]
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) hp hu
  rw [div_le_div_iff₀ hp (hp.trans_le hu)]
  linarith only [mul_le_mul_of_nonneg_right hv hs]

theorem excess_rate (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ y h, rangeChoice n y h A →
      |excess n y h - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [mass_rate g A he] with n ha ev y h hr
  rw [excess,trueExcess,sub_sub_sub_cancel_right,abs_sub_comm]
  exact ha ev y h hr

theorem moving_required (g : Global) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    ∀ y h, rangeChoice n y h A →
      -limitMass n - ε * logUnit n A ≤ excess n y h ∧ excess n y h ≤ ε * logUnit n A := by
  filter_upwards [excess_rate g A he,eventually_ge_atTop 1] with n ha hn ev hm y h hr
  have hx := abs_le.mp (ha ev y h hr)
  have hp : 0 ≤ n * centralMass n := by
    rw [← total_pair hn,half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  have hh : (n:ℝ)*centralMass n ≤ limitMass n :=
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
  unfold trueExcess at hx
  constructor <;> linarith only [hh,hp,hx]

#print axioms lead_pos
#print axioms level_identity
#print axioms level_asymptotic
#print axioms excess_rate
#print axioms moving_required

end ZwsAudit.PrimeMark
end
