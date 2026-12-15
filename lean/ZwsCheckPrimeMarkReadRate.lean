import ZwsCheckPrimeMarkReadCost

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

def residueLevel (l : ℕ) := 12*l+14

lemma penny (l : ℕ) :
    boost l * Crown.unitRate (primaryLevel l) = Crown.unitRate (residueLevel l) := by
  have h : primaryLevel l = 20*l+6+residueLevel l := by unfold primaryLevel residueLevel;omega
  rw [h,boost,Crown.unitRate,Crown.unitRate,pow_add (2:ℝ) (20*l+6) (residueLevel l)]
  field_simp

lemma residue_grows : Tendsto residueLevel atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop n] with l hl
  unfold residueLevel
  omega

theorem survey_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ h k : ℕ, h+k ≤ l → ∀ f : Reader, rated f →
        |survey n l j h k f - f ∅ ∅ * tally n (primaryLevel l) j (start n) (stop n)| ≤
          C*Crown.unitRate (residueLevel l) * capacityAt n := by
  obtain ⟨C,hC,h⟩ := wide_rate g
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 32] with l hl
  have hi : 30 ≤ primaryLevel l := by unfold primaryLevel;omega
  filter_upwards [h _ _ hi (level_spare l)] with j hj
  filter_upwards [hj,cut_ge_nat (gateAt l) 1] with n hn hz ev m k hb f hf
  refine (desk_price hf hb hl hz (hn ev _ _ (full n))).trans_eq ?_
  rw [← penny l]
  ring

theorem survey_small (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ h k : ℕ, h+k ≤ l → ∀ f : Reader, rated f →
        |survey n l j h k f - f ∅ ∅ * tally n (primaryLevel l) j (start n) (stop n)| ≤
          ε*capacityAt n := by
  obtain ⟨C,_,h⟩ := survey_rate g
  filter_upwards [h,residue_grows.eventually (Crown.rate_small C he)] with l hl ht
  filter_upwards [hl] with j hj
  filter_upwards [hj,eventually_ge_atTop 2] with n ha hn ev m k hb f hf
  exact (ha ev m k hb f hf).trans (mul_le_mul_of_nonneg_right ht.le (capacity_nonneg hn ev))

#print axioms penny
#print axioms residue_grows
#print axioms survey_rate
#print axioms survey_small

end ZwsAudit.PrimeMark
end
