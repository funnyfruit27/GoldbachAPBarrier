import ZwsCheckPrimeMarkExtendBound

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

def factorExcess (n : ℕ) (α β : ℝ) :=
  1/4 * capacityAt n + largeFactorSum n (start n) (stop n)
    (powerAt n α) (powerAt n β) - limitMass n

def FactorRoom (α β : ℝ) (A : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → δ * logUnit n A < factorExcess n α β

theorem factor_rate (g : Global) (ha : 0 ≤ α) (ha' : α < 1/4) (hb : 0 ≤ β) (hb' : β < 1/2)
    (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      |factorExcess n α β - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [large_transfer g ha' hb' A (half_pos he),endpoint_rate A (half_pos he),
    eventually_ge_atTop 1] with n hs ht hn ev
  have hh := hs ev _ (mem_Icc.mpr ⟨power_one hn ha,le_rfl⟩)
    _ (mem_Icc.mpr ⟨power_one hn hb,le_rfl⟩) _ _ (full n)
  rw [errorAt,total_pair hn] at hh
  rw [factorExcess,trueExcess,sub_sub_sub_cancel_right,abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (ht ev)]

theorem factor_required (g : Global) (ha : 0 ≤ α) (ha' : α < 1/4) (hb : 0 ≤ β) (hb' : β < 1/2)
    (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      -limitMass n - ε * logUnit n A ≤ factorExcess n α β ∧
        factorExcess n α β ≤ ε * logUnit n A := by
  filter_upwards [factor_rate g ha ha' hb hb' A he,eventually_ge_atTop 1] with n hs hn ev hm
  have hx := abs_le.mp (hs ev)
  have hp : 0 ≤ n * centralMass n := by
    rw [← total_pair hn,half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  have hh : (n:ℝ)*centralMass n ≤ limitMass n :=
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
  unfold trueExcess at hx
  constructor <;> linarith only [hh,hp,hx]

theorem factor_iff_mass (g : Global) (ha : 0 ≤ α) (ha' : α < 1/4) (hb : 0 ≤ β) (hb' : β < 1/2)
    (A : ℕ) : FactorRoom α β A ↔ MassRoom A := by
  constructor <;> rintro ⟨δ,hδ,h⟩ <;> refine ⟨δ/2,half_pos hδ,?_⟩
  · filter_upwards [factor_rate g ha ha' hb hb' A (half_pos hδ),h] with n hs hh ev
    linarith only [abs_le.mp (hs ev),hh ev]
  · filter_upwards [factor_rate g ha ha' hb hb' A (half_pos hδ),h] with n hs hh ev
    linarith only [abs_le.mp (hs ev),hh ev]

theorem factor_iff_count (g : Global) (ha : 0 ≤ α) (ha' : α < 1/4) (hb : 0 ≤ β)
    (hb' : β < 1/2) : FactorRoom α β 2 ↔ CountRoom :=
  (factor_iff_mass g ha ha' hb hb' 2).trans mass_iff_count

theorem via_factor (g : Global) (ha : 0 ≤ α) (ha' : α < 1/4) (hb : 0 ≤ β) (hb' : β < 1/2)
    (hh : FactorRoom α β A) : Sieve.Original :=
  via_moving g ((moving_iff_true g A).mpr ((factor_iff_mass g ha ha' hb hb' A).mp hh))

#print axioms factor_rate
#print axioms factor_required
#print axioms factor_iff_mass
#print axioms factor_iff_count
#print axioms via_factor

end ZwsAudit.PrimeMark
end
