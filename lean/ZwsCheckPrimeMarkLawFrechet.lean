import ZwsCheckPrimeMarkLawJoint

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

def bottomJoin (u v : ℝ) := max 0 (u+v-u*v)
def topJoin (u v : ℝ) := min u v

lemma inv_segments {u v z : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (0 ≤ z ∧ z ≤ u⁻¹ ∧ z ≤ v⁻¹ ∧ u⁻¹+v⁻¹ ≤ 1 + z) ↔
      bottomJoin u v ≤ z*(u*v) ∧ z*(u*v) ≤ topJoin u v := by
  have h0 := mul_pos hu hv
  have h1 : u⁻¹*(u*v) = v := by field_simp
  have h2 : v⁻¹*(u*v) = u := by field_simp
  rw [bottomJoin,max_le_iff,topJoin,le_min_iff]
  constructor
  · rintro ⟨hz,ha,hb,hc⟩
    refine ⟨⟨mul_nonneg hz h0.le,?_⟩,?_⟩
    · linarith only [h1,h2,mul_le_mul_of_nonneg_right hc h0.le]
    exact ⟨(mul_le_mul_of_nonneg_right hb h0.le).trans_eq h2,
      (mul_le_mul_of_nonneg_right ha h0.le).trans_eq h1⟩
  rintro ⟨⟨hz,hc⟩,hb,ha⟩
  refine ⟨nonneg_of_mul_nonneg_left hz h0,(mul_le_mul_iff_left₀ h0).mp
    (ha.trans_eq h1.symm),(mul_le_mul_iff_left₀ h0).mp (hb.trans_eq h2.symm),?_⟩
  exact (mul_le_mul_iff_left₀ h0).mp (by linarith only [h1,h2,hc])

lemma join_support {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    bottomJoin u v ≤ topJoin u v := by
  rw [bottomJoin,topJoin,max_le_iff,le_min_iff,le_min_iff]
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩ <;> nlinarith

lemma MarkLaw.box (w : MarkLaw n M L T) (x : ZMod M) :
    0 ≤ w.mass x true true ∧ w.mass x true true ≤ markChance L x ∧
      w.mass x true true ≤ markChance T ((n:ZMod M)-x) ∧
      markChance L x + markChance T ((n:ZMod M)-x) ≤ 1 + w.mass x true true := by
  refine ⟨w.nn ..,?_,?_,by linarith only [w.forced x]⟩
  · rw [← w.left,Fintype.sum_bool]
    exact le_add_of_nonneg_right (w.nn ..)
  rw [← w.right,Fintype.sum_bool]
  exact le_add_of_nonneg_right (w.nn ..)

#print axioms inv_segments
#print axioms join_support
#print axioms MarkLaw.box

end ZwsAudit.PrimeMark
end
