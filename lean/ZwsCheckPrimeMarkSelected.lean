import ZwsCheckPrimeMarkPanel
import ZwsCheckPrimeMarkDiscard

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

def retainedSet (n i j : ℕ) (U : Finset ℕ) := fieldSet n i U ∩ kept n i j (start n) (stop n)
def retainedSum (n i j : ℕ) (U : Finset ℕ) := ∑ p ∈ retainedSet n i j U, log p^2
def strongCrop (n i r : ℕ) := (crop n r (cut n i)).filter (Twins.both n (cut n 6))
def strongAll (n i : ℕ) (U : Finset ℕ) := U.biUnion (strongCrop n i)

lemma strong_size (hy : 65536 ≤ cut n 6) (hn : 2 ≤ n) (ev : Even n) (hl : 0 < log n)
    (hU : U ⊆ growers n) (i : ℕ) :
    (strongAll n i U).card * log n^2 ≤ sampleFee 6 * capacityAt n * tiltMass n U := by
  have hv := capacity_nonneg hn ev
  have ht : 0 ≤ sampleFee 6 := by unfold sampleFee;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_lower hl hy hU)
    (mul_nonneg ht hv))
  have hs : ((strongAll n i U).card:ℝ) ≤ ∑ r ∈ U, ((strongCrop n i r).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hp,_,_,_,hb⟩ := grower_scale (j:=6) hy le_rfl (hU hr)
  have hh := fixed_cost (U:=strongCrop n i r) hn ev (by decide : 4 ≤ 6) (by omega)
    hp hb (fun _ h => (mem_filter.mp h).2)
    (fun _ h => grower_dvd hp hb (mem_filter.mp h).1)
  rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (r:ℝ))]
  exact le_trans (le_of_eq (by ring)) hh

lemma field_loss (hy : 65536 ≤ cut n 6) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hU : U ⊆ growers n) :
    0 ≤ fieldTotal n i U - retainedSum n i j U ∧
    fieldTotal n i U - retainedSum n i j U ≤
      (strongAll n i U).card * log n^2 + (trash n i).card * log n^2 := by
  let A := fieldSet n i U \ retainedSet n i j U
  have ht : retainedSet n i j U ⊆ fieldSet n i U := inter_subset_left
  have hs : A ⊆ strongAll n i U ∪ trash n i := by
    intro p hp
    obtain ⟨ht',hh⟩ := mem_sdiff.mp hp
    have hw : p ∉ kept n i j (start n) (stop n) := fun h => hh (mem_inter.mpr ⟨ht',h⟩)
    have hv := field_sub i hU ht'
    rcases trim_harvest hy hi hj hz hv hw with h1|h2|h3
    · obtain ⟨r,hr,hu⟩ := mem_biUnion.mp ht'
      exact mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hu,h1⟩⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hv,h2⟩))
    exact mem_union_right _ (mem_union_right _ h3)
  have he : fieldTotal n i U - retainedSum n i j U = ∑ p ∈ A, log p^2 :=
    (eq_sub_of_add_eq (sum_sdiff (f:=fun p : ℕ => log p ^2) ht)).symm
  rw [he]
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  have hc : (A.card:ℝ) ≤ (strongAll n i U).card + ((trash n i).card:ℝ) :=
    by exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  rw [← add_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => pow_le_pow_left₀ (log_nn _) (log_order ?_) 2
  have hh := field_sub i hU (mem_sdiff.mp hp).1
  exact (harvest_info hy hi hj hz hh).2.2.1.2.1.le

#print axioms strong_size
#print axioms field_loss

end ZwsAudit.PrimeMark
end
