import ZwsCheckPrimeMarkVeilInteger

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

def mertensEdge := Real.exp (-Real.eulerMascheroniConstant)

lemma edge_interval : 1/2 < mertensEdge ∧ mertensEdge < 1 := by
  have ht := tilt_third
  unfold tiltPower at ht
  unfold mertensEdge
  constructor <;> linarith only [ht,guard_gamma]

lemma choose_near (hb : β < mertensEdge) (he : 0 < ε) :
    ∃ α, β < α ∧ α < mertensEdge ∧ 1 < lawScale α ∧ lawScale α < 1+ε/16 := by
  have hp : 0 < mertensEdge := exp_pos _
  have h1 : mertensEdge/(1+ε/16) < mertensEdge := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨α,h0,h2⟩ := exists_between (max_lt hb h1)
  obtain ⟨h3,h4⟩ := max_lt_iff.mp h0
  have ha := (div_pos hp (by positivity : 0 < 1+ε/16)).trans h4
  refine ⟨α,h3,h2,?_,?_⟩
  · rwa [lawScale,lt_div_iff₀ ha,one_mul]
  rw [lawScale,div_lt_iff₀ ha,mul_comm]
  exact (div_lt_iff₀ (by positivity)).mp h4

lemma near_inv (he : 0 < ε) (hl : 1 ≤ L) (hu : L ≤ 1+ε/16) :
    1-ε/16 ≤ L⁻¹ := by
  rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hl)]
  nlinarith

lemma near_product (he : 0 < ε) (hu : ε ≤ 1) (hp : 0 < T) (hs : L ≤ (1+ε/4)*T) :
    (1-ε)*L < (1-ε/2)*T := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu))
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_right (by nlinarith) hp

lemma near_zone (ha : 0 < α) (h1 : 1 < lawScale α) (h2 : lawScale α < 1+ε/16) :
    ∀ᶠ n : ℕ in atTop, Even n →
      sigma n ≤ (160/159)*pairFactor n (lawMod n α) ∧
      sigma n ≤ (1+ε/4)*pairFactor n (lawMod n α) ∧
      ∀ p ∈ centralZone n,
        log p * unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (1+ε/16) ∧
        log (n-p:ℕ) * unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (1+ε/16) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min h1
    (lt_min (by norm_num : (1:ℝ)<160/159) (show 1 < 1+ε/4 by linarith)))
  obtain ⟨hc1,hc2⟩ := lt_min_iff.mp hc'
  obtain ⟨hc3,hc4⟩ := lt_min_iff.mp hc2
  filter_upwards [law_ready ha hc hc1,(scaled_unit_limit ha).eventually (gt_mem_nhds h2),
    eventually_ge_atTop 1] with n h hh hn ev
  obtain ⟨h0,hz⟩ := h ev
  have hH := factor_pos ev (law_pos n α)
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right hc3.le hH.le),
    h0.trans (mul_le_mul_of_nonneg_right hc4.le hH.le),fun p hp => ?_⟩
  have hx := zone_window hn hp
  have hf := fraction_pos (law_pos n α)
  exact ⟨⟨hc.le.trans (hz p hp).1,(mul_le_mul_of_nonneg_right hx.2.1 hf.le).trans hh.le⟩,
    ⟨hc.le.trans (hz p hp).2,(mul_le_mul_of_nonneg_right hx.2.2.2 hf.le).trans hh.le⟩⟩

#print axioms edge_interval
#print axioms choose_near
#print axioms near_inv
#print axioms near_product
#print axioms near_zone

end ZwsAudit.PrimeMark
end
