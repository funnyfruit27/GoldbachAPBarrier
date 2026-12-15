import ZwsCheckPrimeMarkVeilAssemble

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

def CanSift (n M : ℕ) [NeZero M] (L T : ℝ) (𝒟 : ℕ → Prop) :=
  ∀ Z ∈ Set.Icc (0:ℝ) (sigma n), ∃ w : SiftLaw n M L T 𝒟, w.jointMass = Z ∧
    (Z = 0 → ∀ x : ZMod M, IsUnit x → IsUnit ((n:ZMod M)-x) → w.weight x = 0)

lemma inverse_save (hl : 1 ≤ L) (hu : L ≤ 10/9) : 9/10 ≤ L⁻¹ := by
  rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hl)]
  linarith

lemma choose_sift (h : BandData n α θ m) (ev : Even n) {𝒟 : ℕ → Prop} (h1 : 𝒟 1)
    (hs : ∀ d : ℕ, 1 ≤ d → 𝒟 d → ShelfTest n α θ m d)
    (hl : L*unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (10/9))
    (ht : T*unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (10/9))
    (hb : sigma n ≤ 160/159*pairFactor n (lawMod n α)) : CanSift n (lawMod n α) L T 𝒟 := by
  intro Z hz
  let u := L*unitFraction (lawMod n α)
  let v := T*unitFraction (lawMod n α)
  let P := u*v*pairFactor n (lawMod n α)
  let S := u⁻¹+v⁻¹-1
  have hH := factor_pos ev (law_pos n α)
  have hP : pairFactor n (lawMod n α) ≤ P :=
    le_mul_of_one_le_left hH.le (one_le_mul_of_one_le_of_one_le hl.1 ht.1)
  have hp := hH.trans_le hP
  have hS : 4/5 ≤ S := by
    unfold S u v
    linarith only [inverse_save hl.1 hl.2,inverse_save ht.1 ht.2]
  let c := S-Z/P
  have hc : |c| ≤ S := by
    have hd : Z/P ≤ 8/5 := by
      rw [div_le_iff₀ hp]
      linarith only [hP,hH,hb,hz.2]
    unfold c
    exact abs_le.mpr ⟨by linarith only [hd,hS],sub_le_self _ (div_nonneg hz.1 hp.le)⟩
  refine ⟨makeSiftLaw h h1 hs hl.1 ht.1 hc,?_,?_⟩
  · rw [makeSiftLaw_joint]
    change (S-c)*P = Z
    rw [show S-c = Z/P by unfold c;ring,div_mul_cancel₀ _ hp.ne']
  intro hz0 x hx hy
  change coupledRaw n α θ m u⁻¹ v⁻¹ c x = 0
  rw [coupledRaw_on_both h hx hy]
  change S-c = 0
  unfold c
  rw [hz0,zero_div,sub_zero,sub_self]

#print axioms inverse_save
#print axioms choose_sift

end ZwsAudit.PrimeMark
end
