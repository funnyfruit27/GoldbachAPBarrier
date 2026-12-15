import ZwsCheckPrimeMarkLawInterval
import ZwsCheckPrimeMarkLawSharp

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

def lawScale (α : ℝ) := exp (-Real.eulerMascheroniConstant) / α

lemma law_scale_bounds (ha : cutEdge < α) (hb : α < 2*cutEdge) :
    1 < lawScale α ∧ lawScale α < 2 := by
  have hh := cut_edge_quarter.trans ha
  have hp : 0 < α := by linarith
  unfold cutEdge at ha hb
  rw [lawScale,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

lemma joint_exists (ev : Even n) (hl : 1 ≤ L*unitFraction M) (ht : 1 ≤ T*unitFraction M)
    [NeZero M] :
    ∃ w : MarkLaw n M L T, w.jointMass =
      bottomJoin (L*unitFraction M) (T*unitFraction M) * pairFactor n M := by
  rw [law_sharp ev hl ht]
  exact ⟨le_rfl,mul_le_mul_of_nonneg_right (join_support hl ht)
    (factor_pos ev (NeZero.pos M)).le⟩

lemma law_feasible (ha : 0 < α) (hb : α < 2*cutEdge) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ centralZone n,
      1 ≤ log p*unitFraction (lawMod n α) ∧ 1 ≤ log (n-p:ℕ)*unitFraction (lawMod n α) := by
  have hx : 1 < lawScale α := by
    rw [lawScale,lt_div_iff₀ ha]
    unfold cutEdge at hb
    linarith
  filter_upwards [eventually_ge_atTop 1,(scaled_unit_inner ha).eventually (lt_mem_nhds hx)]
    with n hn hh p hp
  obtain ⟨h1,_,h2,_⟩ := zone_window hn hp
  have hf := (fraction_pos (law_pos n α)).le
  exact ⟨hh.le.trans (mul_le_mul_of_nonneg_right h1 hf),
    hh.le.trans (mul_le_mul_of_nonneg_right h2 hf)⟩

lemma law_exp_tends (ha : 0 < α) :
    Tendsto (fun n : ℕ => exp (2 * log n / powerAt n α)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => 2*log n/(powerAt n α:ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [power_ge ha 1,power_logs ha 1 (4/ε),
      logNatTop.eventually (eventually_gt_atTop 0)] with n hz hu hl
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ he] at hu
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),
      div_lt_iff₀ (by exact_mod_cast hz : (0:ℝ)<powerAt n α)]
    linarith only [hu,hl]
  simpa only [Real.exp_zero] using hs.rexp

lemma join_floor {u v y : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : u ≤ y) (hy : v ≤ y) :
    2*y-y*y ≤ bottomJoin u v := by
  refine le_trans ?_ (le_max_right _ _)
  linarith only [mul_le_mul (sub_le_sub hx (le_refl (1:ℝ))) (sub_le_sub hy (le_refl (1:ℝ)))
    (sub_nonneg.mpr hv) (sub_nonneg.mpr (hu.trans hx))]

#print axioms law_scale_bounds
#print axioms joint_exists
#print axioms law_feasible
#print axioms law_exp_tends
#print axioms join_floor

end ZwsAudit.PrimeMark
end
