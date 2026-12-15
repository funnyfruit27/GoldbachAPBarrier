import ZwsCheckPrimeMarkGuardHoles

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

variable [NeZero M] {𝒟 : ℕ → Prop}

lemma ShortLaw.first_le (w : ShortLaw n M L T 𝒟) (x : ZMod M) :
    w.first x ≤ 1 := by
  have h := w.box x
  linarith only [h.2.2.2,h.2.2.1]

lemma ShortLaw.second_le (w : ShortLaw n M L T 𝒟) (x : ZMod M) :
    w.second x ≤ 1 := by
  have h := w.box ((n:ZMod M)-x)
  rw [sub_sub_cancel] at h
  linarith only [h.2.2.2,h.2.1]

lemma ShortLaw.cover (w : ShortLaw n M L T 𝒟) :
    spotCount n M ≤ (∑ x, w.both x) + (holeCount n w.first + holeCount n w.second) := by
  have h : holeCount n w.second =
      ∑ x : ZMod M, doubleSpot n x * (1-w.second ((n:ZMod M)-x)) := by
    rw [holeCount,← (Equiv.subLeft (n:ZMod M)).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    change doubleSpot n ((n:ZMod M)-x) * (1-w.second ((n:ZMod M)-x)) = _
    rw [doubleSpot,doubleSpot,sub_sub_cancel,mul_comm (unitFlag ((n:ZMod M)-x))]
  rw [h,holeCount,spotCount,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hx := w.box x
  unfold doubleSpot unitFlag
  split_ifs <;> linarith only [hx.1,hx.2.2.2]

theorem complement_finite (ev : Even n) (hr : 1 ≤ R) (ht : ∀ d, 1 ≤ d → d ≤ R*R → 𝒟 d)
    (w : ShortLaw n M L T 𝒟) :
    spotCount n M * beamHeight n M R ≤ (∑ x, w.both x)*beamHeight n M R +
      (2-(L*unitFraction M)⁻¹-(T*unitFraction M)⁻¹)*(M.totient:ℝ) := by
  have hl := holes_budget ev hr w.left w.first_le ht
  have hu := holes_budget ev hr w.right w.second_le ht
  have hh := beam_floor ev hr M
  linarith only [mul_le_mul_of_nonneg_right w.cover (zero_le_one.trans hh),hl,hu]

#print axioms ShortLaw.first_le
#print axioms ShortLaw.second_le
#print axioms ShortLaw.cover
#print axioms complement_finite

end ZwsAudit.PrimeMark
end
