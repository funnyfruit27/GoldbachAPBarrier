import ZwsCheckPrimeMarkTiltAvoid
import ZwsCheckPrimeMarkTiltView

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

def ShortLaw.blend (w v : ShortLaw n M L T 𝒟) (hc : C ∈ Set.Icc (0:ℝ) 1) :
    ShortLaw n M L T 𝒟 where
  first x := (1-C)*w.first x + C*v.first x
  second x := (1-C)*w.second x + C*v.second x
  both x := (1-C)*w.both x + C*v.both x
  left := w.left.blend v.left C
  right := w.right.blend v.right C
  box x := by
    obtain ⟨hw1,hw2,hw3,hw4⟩ := w.box x
    obtain ⟨hv1,hv2,hv3,hv4⟩ := v.box x
    have h1 := sub_nonneg.mpr hc.2
    have h2 := hc.1
    refine ⟨add_nonneg (mul_nonneg h1 hw1) (mul_nonneg h2 hv1),
      add_le_add (mul_le_mul_of_nonneg_left hw2 h1) (mul_le_mul_of_nonneg_left hv2 h2),
      add_le_add (mul_le_mul_of_nonneg_left hw3 h1) (mul_le_mul_of_nonneg_left hv3 h2),?_⟩
    linarith only [mul_le_mul_of_nonneg_left hw4 h1,mul_le_mul_of_nonneg_left hv4 h2]

lemma ShortLaw.blend_mass (w v : ShortLaw n M L T 𝒟) (hc : C ∈ Set.Icc (0:ℝ) 1) :
    (w.blend v hc).jointMass = (1-C)*w.jointMass + C*v.jointMass := by
  rw [ShortLaw.joint,ShortLaw.joint,ShortLaw.joint]
  simp only [ShortLaw.blend,add_mul,mul_assoc,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem disjoint_interval {B : ℕ → ℝ} (hi : Invisible n M 𝒟 B) (h : BiasBounds M C B)
    (hl : C ≤ L*unitFraction M) (ht : C ≤ T*unitFraction M) (hc : 1 ≤ C)
    (ev : Even n) (hz : Z ∈ Set.Icc (0:ℝ) (C * pairFactor n M)) :
    ∃ w : ShortLaw n M L T 𝒟, w.jointMass = Z ∧ (Z = 0 → ∀ x, w.mass x true true = 0) := by
  let w := disjointLaw hi h hl ht
  let E := topJoin (L*unitFraction M) (T*unitFraction M) * pairFactor n M
  have hf := factor_pos ev (NeZero.pos M)
  have he : C * pairFactor n M ≤ E :=
    mul_le_mul_of_nonneg_right (le_min hl ht) hf.le
  have hp := (mul_pos h.pos hf).trans_le he
  have hm : Z/E ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hz.1 hp.le,(div_le_iff₀ hp).mpr (by rw [one_mul];exact hz.2.trans he)⟩
  obtain ⟨v,hv⟩ := (law_sharp ev (hc.trans hl) (hc.trans ht) E).mpr
    ⟨mul_le_mul_of_nonneg_right (join_support (hc.trans hl) (hc.trans ht)) hf.le,le_rfl⟩
  refine ⟨w.blend (v.short 𝒟) hm,?_,?_⟩
  · have h0 : w.jointMass = 0 := by rw [ShortLaw.joint];simp [w,disjointLaw]
    rw [ShortLaw.blend_mass,h0,v.short_joint,hv,mul_zero,zero_add,div_mul_cancel₀ _ hp.ne']
  intro hz x
  change (1-Z/E)*0 + Z/E * v.mass x true true = 0
  simp [hz]

#print axioms ShortLaw.blend_mass
#print axioms disjoint_interval

end ZwsAudit.PrimeMark
end
