import ZwsCheckPrimeMarkEdgeDuo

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

def duoExcess (n D H : ℕ) :=
  capacityAt n / 4 + duoBase n D H - duoBill n D H - limitMass n

def DuoRoom (α : ℝ) (A : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ D ∈ Icc 1 (powerAt n α), ∃ H ∈ Icc 1 (powerAt n α), δ * logUnit n A < duoExcess n D H

theorem duo_rate (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |duoExcess n D H - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [duo_transfer g ha A (half_pos he),endpoint_rate A (half_pos he),
    eventually_ge_atTop 1] with n hs ht hn ev D hd H hh
  have hv := hs ev D hd H hh
  rw [errorAt,total_pair hn] at hv
  rw [duoExcess,trueExcess,sub_sub_sub_cancel_right,abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp (ht ev)]

theorem duo_required (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      capacityAt n / 4 - limitMass n - ε * logUnit n A ≤ duoBill n D H - duoBase n D H ∧
      duoBill n D H - duoBase n D H ≤ capacityAt n / 4 + ε * logUnit n A := by
  filter_upwards [duo_rate g ha A he,eventually_ge_atTop 1] with n hs hn ev hm D hd H hh
  have hx := abs_le.mp (hs ev D hd H hh)
  have hp : 0 ≤ n * centralMass n := by
    rw [← total_pair hn,half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  have hl : (n:ℝ)*centralMass n ≤ limitMass n :=
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
  unfold trueExcess duoExcess at hx
  constructor <;> linarith only [hl,hp,hx]

theorem duo_iff_mass (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) (A : ℕ) :
    DuoRoom α A ↔ MassRoom A := by
  constructor <;> rintro ⟨δ,hδ,h⟩ <;> refine ⟨δ/2,half_pos hδ,?_⟩
  · filter_upwards [duo_rate g hb A (half_pos hδ),h] with n hs hh ev
    obtain ⟨D,hd,H,hH,h1⟩ := hh ev
    linarith only [abs_le.mp (hs ev D hd H hH),h1]
  filter_upwards [duo_rate g hb A (half_pos hδ),h,eventually_ge_atTop 1] with n hs hh hn ev
  have hq : powerAt n α ∈ Icc 1 (powerAt n α) := mem_Icc.mpr ⟨power_one hn ha,le_rfl⟩
  exact ⟨_,hq,_,hq,by linarith only [abs_le.mp (hs ev _ hq _ hq),hh ev]⟩

theorem duo_iff_count (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) :
    DuoRoom α 2 ↔ CountRoom := (duo_iff_mass g ha hb 2).trans mass_iff_count

theorem via_duo (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) (h : DuoRoom α A) :
    Sieve.Original :=
  via_moving g ((moving_iff_true g A).mpr ((duo_iff_mass g ha hb A).mp h))

#print axioms duo_rate
#print axioms duo_required
#print axioms duo_iff_mass
#print axioms duo_iff_count
#print axioms via_duo

end ZwsAudit.PrimeMark
end
