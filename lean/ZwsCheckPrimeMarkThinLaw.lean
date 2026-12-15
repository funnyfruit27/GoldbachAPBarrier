import ZwsCheckPrimeMarkMass
import ZwsCheckPrimeMarkThinConst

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

theorem thin_law (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ v : ℕ, 6 ≤ v → v ≤ i →
      ∀ j : ℕ, 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
        |retainedSum n i j (firstBand n v) - firstConst*2^(i-v)*capacityAt n| ≤
          C*2^(i-v)*widthAt v*capacityAt n := by
  obtain ⟨C,hC,h⟩ := retained_law g
  have ht := mConst_pos
  refine ⟨9*C+100*mConst,by positivity,?_⟩
  filter_upwards [h] with i hi
  intro v hv hvi j hj
  filter_upwards [hi j hj,mass_linear hv,eventually_ge_atTop 2] with n ha hb hn ev
  exact merge_error hvi hC (capacity_nonneg hn ev) (ha ev _ (first_sub n hv)) hb.1 hb.2

theorem single_band (g : Global) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, 6 ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n →
        |retainedSum n i j (firstBand n i) - firstConst*capacityAt n| ≤
          ε*capacityAt n := by
  obtain ⟨C,_,h⟩ := thin_law g
  filter_upwards [h,eventually_ge_atTop 6,exp_gain he C] with i hi h0 hx
  intro j hj
  filter_upwards [hi i h0 le_rfl j hj,eventually_ge_atTop 2] with n h1 hn ev
  have ht := h1 ev
  rw [Nat.sub_self,pow_zero,mul_one,mul_one,widthAt,← mul_div_assoc,mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hx)
    (capacity_nonneg hn ev))

#print axioms thin_law
#print axioms single_band

end ZwsAudit.PrimeMark
end
