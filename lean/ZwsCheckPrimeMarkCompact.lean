import ZwsCheckPrimeMarkBanded
import ZwsCheckPrimeMarkTariffs
import ZwsCheckPrimeMarkAverageCap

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

def shortGroup (n l j : ℕ) := (bin n l j).filter fun p => num p ≤ 4*l
def highGroup (n l j : ℕ) := (bin n l j).filter fun p => ¬ num p ≤ 4*l
def lows (n l j : ℕ) := ∑ p ∈ shortGroup n l j, gain n l p
def highs (n l j : ℕ) := ∑ p ∈ highGroup n l j, gain n l p

lemma exact_split (n l j : ℕ) :
    lows n l j + highs n l j = collective n l j := by
  exact sum_filter_add_sum_filter_not (bin n l j) (fun p => num p ≤ 4*l) (gain n l)

lemma small_omission (hl : 4 ≤ l) (hz : 4 ≤ cut n (secondLevel l))
    (ht : 0 < cut n (factorLevel l)) (hu : U ⊆ shortGroup n l j) :
    -∑ p ∈ U, gain n l p ≤
      ∑ p ∈ U, bandCost n (primaryLevel l) (factorLevel l) (shortCut n l) (4*l) p := by
  obtain ⟨_,hd,hh⟩ := range_short hl hz
  rw [← sum_neg_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_filter.mp (hu hp)
  exact cover_negative (both_here (mem_filter.mp ha).1)
    (node_at (full n) ha false) hb ht hh hd

theorem compact_loss :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 4 ≤ l → ∀ᶠ n : ℕ in atTop, Even n →
      ∀ j : ℕ, ∀ U ⊆ shortGroup n l j,
      -∑ p ∈ U, gain n l p ≤ C/2^l * 2^(primaryLevel l) * capacityAt n := by
  obtain ⟨C,hC,h⟩ := covering_fee
  refine ⟨C,hC,?_⟩
  intro l hl
  filter_upwards [h l hl,cut_ge_nat (secondLevel l) 4,cut_ge_nat (factorLevel l) 1]
    with n ht hz hx ev j U hu
  refine (small_omission hl hz hx hu).trans (ht ev U ?_)
  intro p hp
  have hv : p ∈ bin n l j := (mem_filter.mp (hu hp)).1
  exact both_here (mem_filter.mp hv).1

lemma contained (hy : 65536 ≤ cut n 6) (hl : 4 ≤ l) (j : ℕ) :
    orchard n (primaryLevel l) j ⊆ shortGroup n l j := by
  intro p hp
  obtain ⟨hm,hk⟩ := mem_inter.mp hp
  exact mem_filter.mpr ⟨hk,(min_square hy hm).trans (by omega)⟩

theorem compact_positive (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, 6 ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n →
      δ*2^(primaryLevel l)*capacityAt n ≤ lows n l j := by
  obtain ⟨C,hC,h⟩ := compact_loss
  obtain ⟨c,hc,ht⟩ := positive_reserve g
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [exp_gain hc (2*C),eventually_ge_atTop 4,primary_grows.eventually ht]
    with l he hl hh
  intro j hj
  filter_upwards [h l hl,hh j hj,cut_ge_nat 6 65536,eventually_ge_atTop 2,cut_ge_nat (secondLevel l) 4]
    with n ha hb hy hn hz ev
  obtain ⟨hd,hu,_⟩ := range_short hl hz
  have hp := hb ev _ hd hu
  let U := shortGroup n l j \ orchard n (primaryLevel l) j
  have hv := ha ev j U sdiff_subset
  have hs := sum_sdiff (f:=gain n l) (contained hy hl j)
  have hf : C/2^l ≤ c/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^l)]
    linarith only [he]
  have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf
    (by positivity : 0 ≤ (2:ℝ)^(primaryLevel l))) (capacity_nonneg hn ev)
  change c*2^(primaryLevel l)*capacityAt n ≤ ∑ p ∈ orchard n (primaryLevel l) j, gain n l p at hp
  unfold U at hv
  unfold lows
  linarith only [hv,hs,hp,hg]

#print axioms exact_split
#print axioms small_omission
#print axioms compact_loss
#print axioms contained
#print axioms compact_positive

end ZwsAudit.PrimeMark
end
