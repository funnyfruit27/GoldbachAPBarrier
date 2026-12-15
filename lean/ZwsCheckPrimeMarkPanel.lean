import ZwsCheckPrimeMarkMeasured
import ZwsCheckPrimeMarkPerRow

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

def fieldSet (n i : ℕ) (U : Finset ℕ) := U.biUnion fun r => crop n r (cut n i)
def fieldTotal (n i : ℕ) (U : Finset ℕ) := ∑ p ∈ fieldSet n i U, log p ^ 2

lemma field_sub (i : ℕ) (hU : U ⊆ growers n) : fieldSet n i U ⊆ harvest n i := by
  intro p h
  obtain ⟨r,hr,he⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨r,hU hr,he⟩

lemma all_rows (hy : 65536 ≤ cut n 6) (hU : U ⊆ growers n) (i : ℕ) :
    fieldTotal n i U = ∑ r ∈ U, rawRow n i r := by
  refine sum_biUnion ?_
  intro r hr s hs hne
  obtain ⟨hp,_,_,_,h1⟩ := grower_scale (j:=6) hy le_rfl (hU hr)
  obtain ⟨ht,_,_,_,h2⟩ := grower_scale (j:=6) hy le_rfl (hU hs)
  exact disjoint_left.mpr fun p h h' => hne (crop_unique hp ht h1 h2 h h')

lemma tilt_lower (hl : 0 < log n) (hy : 65536 ≤ cut n 6)
    (hU : U ⊆ growers n) :
    (∑ r ∈ U, (r:ℝ)⁻¹) ≤ tiltMass n U := by
  refine sum_le_sum fun r hr => ?_
  have hb := (grower_scale (j:=6) hy le_rfl (hU hr)).2.2.2.2
  rw [← one_div]
  exact div_le_div_of_nonneg_right (tilt_range hl (by omega : r^2 ≤ n)).1 (Nat.cast_nonneg _)

lemma tilt_nn (hl : 0 < log n) (hy : 65536 ≤ cut n 6)
    (hU : U ⊆ growers n) : 0 ≤ tiltMass n U :=
  (sum_nonneg (fun r _ => by positivity)).trans (tilt_lower hl hy hU)

theorem raw_estimate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ U ⊆ growers n, |fieldTotal n i U - expectedAt n i * tiltMass n U| ≤
        C * (capacityAt n / 2^i) * tiltMass n U := by
  obtain ⟨C,hC,h⟩ := row_control g
  refine ⟨1+2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 6] with i ht hi
  filter_upwards [ht,raw_accuracy i hi,cut_ge_nat 6 65536,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n ha hb hy hn hl ev U hU
  have hv := capacity_nonneg hn ev
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_lower hl hy hU) (by positivity :
    0 ≤ (1+2*C)*(capacityAt n/2^i)))
  rw [all_rows hy hU,tiltMass,mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨hp,_,_,_,hf⟩ := grower_scale (j:=6) hy le_rfl (hU hr)
  obtain ⟨h1,h2⟩ := tilt_range hl (by omega : r^2 ≤ n)
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have hh := mul_le_mul h2 (ha ev r (hU hr)) (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg (zero_le_one.trans h1),← abs_mul,mul_sub] at hh
  have he := (abs_sub_le _ _ _).trans (add_le_add (hb ev r (hU hr)) hh)
  rw [← div_eq_mul_inv,le_div_iff₀ hr0,mul_comm _ (r:ℝ)]
  have hu : (r:ℝ) * (rawRow n i r - expectedAt n i * (tilted n r / r)) =
      r*rawRow n i r - tilted n r * expectedAt n i := by field_simp
  rw [← abs_of_pos hr0,← abs_mul,abs_of_pos hr0,hu]
  exact he.trans_eq (by ring)

#print axioms field_sub
#print axioms all_rows
#print axioms tilt_lower
#print axioms tilt_nn
#print axioms raw_estimate

end ZwsAudit.PrimeMark
end
