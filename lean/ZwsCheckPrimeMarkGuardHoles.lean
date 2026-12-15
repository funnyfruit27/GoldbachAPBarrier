import ZwsCheckPrimeMarkGuardSquare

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

variable [NeZero M] {𝒟 : ℕ → Prop} {a : ZMod M → ℝ}

def doubleSpot (n : ℕ) (x : ZMod M) := unitFlag x * unitFlag ((n:ZMod M)-x)
def holeCount (n : ℕ) (a : ZMod M → ℝ) := ∑ x, doubleSpot n x * (1-a x)
def spotCount (n M : ℕ) [NeZero M] := ∑ x : ZMod M, doubleSpot n x

lemma holes_units (n : ℕ) (a : ZMod M → ℝ) :
    holeCount n a = ∑ u : (ZMod M)ˣ, unitFlag ((n:ZMod M)-(u:ZMod M)) * (1-a u) := by
  rw [holeCount,←sum_unit_only (fun x : ZMod M => unitFlag ((n:ZMod M)-x) * (1-a x))]
  refine sum_congr rfl fun x _ => ?_
  rw [doubleSpot,unitFlag]
  split <;> simp

lemma spots_eq (n M : ℕ) [NeZero M] :
    spotCount n M = (M.totient:ℝ)*reducibleDensity n M := by
  have h0 := NeZero.pos M
  change (∑ x : ZMod M, unitFlag x * unitFlag ((n:ZMod M)-x)) = _
  have h := joint_flags n M
  rw [unitFraction,div_mul_eq_mul_div] at h
  exact (div_left_inj₀ (by positivity : (M:ℝ) ≠ 0)).mp h

lemma holes_budget (ev : Even n) (hr : 1 ≤ R) (h : Tracks 𝒟 L a) (hu : ∀ x, a x ≤ 1)
    (ht : ∀ d, 1 ≤ d → d ≤ R*R → 𝒟 d) :
    holeCount n a * beamHeight n M R ≤ (1-(L*unitFraction M)⁻¹)*(M.totient:ℝ) := by
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (beam_floor ev hr M))
  rw [← beam_energy ev h ht,holes_units,sum_mul,sum_mul]
  refine sum_le_sum fun u _ => ?_
  have hn := sub_nonneg.mpr (hu u)
  rw [unitFlag]
  split
  next hx =>
    rw [twinVal,beam_full hx]
    exact le_of_eq (by ring)
  rw [zero_mul,zero_mul,zero_mul]
  exact mul_nonneg hn (sq_nonneg _)

#print axioms holes_units
#print axioms spots_eq
#print axioms holes_budget

end ZwsAudit.PrimeMark
end
