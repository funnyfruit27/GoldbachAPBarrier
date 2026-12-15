import ZwsCheckPrimeMarkSelected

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

def windowError (n i : ℕ) (U : Finset ℕ) := (tiltMass n U + 1 / 2^i) * capacityAt n

theorem retained_estimate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, 6 ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ growers n,
      |retainedSum n i j U - expectedAt n i * tiltMass n U| ≤ C * windowError n i U := by
  obtain ⟨C,hC,h⟩ := raw_estimate g
  obtain ⟨K,hK,hk⟩ := trash_weight
  have ht : 0 ≤ sampleFee 6 := by unfold sampleFee;positivity
  refine ⟨C+K+sampleFee 6,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 6] with i hi hi0
  intro j hj
  filter_upwards [hi,hk i hi0,cut_ge_nat 6 65536,cut_ge_nat j 1,
    eventually_ge_atTop 2,logNatTop.eventually (eventually_gt_atTop 0)]
    with n ha hb hy hz hn hl ev U hu
  have hx := tilt_nn hl hy hu
  have hs := capacity_nonneg hn ev
  have hc := strong_size hy hn ev hl hu i
  obtain ⟨h1,h2⟩ := field_loss hy hi0 hj hz hu
  have hm := ha ev U hu
  have hv := hb ev
  have he : capacityAt n / 2^i ≤ capacityAt n :=
    div_le_self hs (one_le_pow₀ (by norm_num))
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hx
  refine (abs_sub_le _ (fieldTotal n i U) _).trans ?_
  rw [abs_sub_comm (retainedSum ..),abs_of_nonneg h1]
  have hw := add_le_add (h2.trans (add_le_add hc hv)) (hm.trans hh)
  refine hw.trans ?_
  unfold windowError
  have hv' : 0 ≤ capacityAt n/2^i := by positivity
  rw [add_mul (tiltMass n U),one_div,inv_mul_eq_div]
  linarith only [mul_nonneg hC.le hv',mul_nonneg ht hv',
    mul_nonneg hK.le (mul_nonneg hx hs)]

lemma select_value (hy : 65536 ≤ cut n 6) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hd : 1 ≤ D) (hu : D ≤ standard n)
    (hU : U ⊆ growers n) :
    ∑ p ∈ retainedSet n i j U, interaction n D false p = retainedSum n i j U := by
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hx,_⟩ := mem_inter.mp hp
  have ht := harvest_info hy hi hj hz (field_sub i hU hx)
  have hv := ht.2.2.2.2.1
  rw [interaction,show atSide false n p=p by rfl,full_plain ht.2.2.1.1 hv (hd.trans hu) le_rfl,
    full_plain ht.2.2.1.1 hv hd hu,sq]

#print axioms retained_estimate
#print axioms select_value

end ZwsAudit.PrimeMark
end
