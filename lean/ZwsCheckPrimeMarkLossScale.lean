import ZwsCheckPrimeMarkLossLimit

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

def SavesRate (α : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ D ∈ Icc 1 (powerAt n α), ∃ H ∈ Icc 1 (powerAt n α),
      loss n D H < capacityAt n / 4 - (lead+δ)*logUnit n 2

lemma saves_rate_duo (α : ℝ) : SavesRate α ↔ DuoRoom α 2 := by
  constructor
  · rintro ⟨δ,he,h⟩
    refine ⟨δ/2,half_pos he,?_⟩
    filter_upwards [h,level_asymptotic (half_pos he)] with n hx hv ev
    obtain ⟨D,hd,H,hh,h1⟩ := hx ev
    rw [loss] at h1
    exact ⟨D,hd,H,hh,by rw [duoExcess];linarith only [h1,(hv ev).2]⟩
  rintro ⟨δ,he,h⟩
  refine ⟨δ,he,?_⟩
  filter_upwards [h,level_asymptotic he] with n hx hv ev
  obtain ⟨D,hd,H,hh,h1⟩ := hx ev
  rw [duoExcess] at h1
  exact ⟨D,hd,H,hh,by rw [loss];linarith only [h1,(hv ev).1]⟩

theorem saves_rate_count (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) :
    SavesRate α ↔ CountRoom :=
  (saves_rate_duo α).trans (duo_iff_count g ha hb)

theorem via_savings (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) (h : SavesRate α) :
    Sieve.Original :=
  via_duo g ha hb ((saves_rate_duo α).mp h)

theorem loss_candidate (g : Global) (ha : α < 1/4) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      capacityAt n / 4 - (lead+ε)*logUnit n 2 ≤ loss n D H ∧
        loss n D H ≤ capacityAt n / 4 + ε*logUnit n 2 := by
  filter_upwards [duo_required g ha 2 (half_pos he),level_asymptotic (half_pos he),
    nonnegative_gain g ha 2 he] with n hs hl hu ev hm D hd H hh
  refine ⟨?_,hu ev D hd H hh⟩
  rw [loss]
  linarith only [(hs ev hm D hd H hh).1,(hl ev).2]

theorem ratio_typical (g : Global) (ha : α < 1/4) (A B : ℕ) (he : 0 < ε) :
    FewBad A (fun n => ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |duoBase n D H/duoBill n D H - 1| ≤ ε / log n^B) := by
  refine (loss_typical g ha A B he).lift ?_
  filter_upwards [nine_quarters ha,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n h hn hl ev hv D hd H hh
  have hb := h ev D hd H hh
  have hh' := capacity_nonneg hn ev
  have hm : 0 < duoBill n D H := by linarith
  have hs := hv D hd H hh
  rw [loss,abs_sub_comm,logUnit,← mul_div_assoc] at hs
  rw [div_sub_one hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm,div_mul_eq_mul_div]
  exact hs.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : capacityAt n ≤ duoBill n D H) he.le)
    (by positivity))

#print axioms saves_rate_duo
#print axioms saves_rate_count
#print axioms via_savings
#print axioms loss_candidate
#print axioms ratio_typical

end ZwsAudit.PrimeMark
end
