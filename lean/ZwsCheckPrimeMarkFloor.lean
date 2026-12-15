import ZwsCheckPrimeMarkRightBridge
import ZwsCheckPrimeMarkFirmWitness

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

def primeCenters (n : ℕ) := (ZwsAudit.central n).filter fun p => p.Prime ∧ (n-p).Prime
def centerVolume (n : ℕ) := (primeCenters n).card * log n^2

lemma prime_total (hn : 1 ≤ n) :
    (n:ℝ)*centralMass n = ∑ p ∈ primeCenters n, log p * log (n-p:ℕ) := by
  rw [← total_pair hn,half_character,primeCenters,central_eq hn,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases hm : (n-p).Prime <;> simp [pairValue,ZwsAudit.theta,hp,hm]

theorem centerVolume_bounds (hn : 1 ≤ n) (hl : 10 ≤ log n) :
    81/100 * centerVolume n ≤ n*centralMass n ∧ n*centralMass n ≤ centerVolume n := by
  rw [prime_total hn,centerVolume,mul_left_comm (81/100:ℝ),← nsmul_eq_mul,← sum_const,
    ← nsmul_eq_mul,← sum_const]
  constructor
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := (central_mem hn).mp ha
    have hx := ZwsAudit.inner_log hl hb h1
    have hy := ZwsAudit.inner_log hl hc (by omega)
    refine le_trans ?_ (mul_le_mul hx hy (by linarith : (0:ℝ) ≤ 9/10*log n) (log_nn p))
    exact le_of_eq (by ring)
  · refine sum_le_sum fun p hp => ?_
    have hx := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    rw [sq]
    exact mul_le_mul (log_order hx.le) (log_order (Nat.sub_le n p)) (log_nn _) (log_nn _)

def PositiveDensity : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    c*capacityAt n < centerVolume n

theorem floor_iff_density (g : Global) : MassFloor ↔ PositiveDensity := by
  have hg (n : ℕ) : LocalGRH n := by
    intro d hd _ χ _ s h0 h1 h2
    exact @g d hd χ s h0 h1 h2
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [h,eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 10)]
      with n hx hn hL ev
    exact (hx ev (hg n)).trans_le (centerVolume_bounds hn hL).2
  · rintro ⟨c,hc,h⟩
    refine ⟨81/100*c,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop 10)]
      with n hx hn hL ev _
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left (hx ev) (by norm_num : (0:ℝ) < 81/100)).trans_le
      (centerVolume_bounds hn hL).1

theorem right_iff_density (g : Global) : RemainingRight ↔ PositiveDensity :=
  (right_iff_floor g).trans (floor_iff_density g)

theorem unseen_iff_density (g : Global) : RemainingUnseen ↔ PositiveDensity :=
  (unseen_iff_floor g).trans (floor_iff_density g)

#print axioms prime_total
#print axioms centerVolume_bounds
#print axioms floor_iff_density
#print axioms right_iff_density
#print axioms unseen_iff_density

end ZwsAudit.PrimeMark
end
