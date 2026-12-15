import ZwsCheckPrimeMarkMidLight
import ZwsCheckPrimeMarkRightPrice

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

def lateThin (n l : ℕ) := loose n (primaryLevel l) (midLevel l) (quota l) (growers n)
def readySet (n l j : ℕ) :=
  (orchard n (primaryLevel l) j).filter (fun p => (rightLabel n l (quota l) p).card = quota l)

lemma whole_band (n : ℕ) : firstBand n 6 = growers n := by
  ext r
  rw [in_first,growers,ProductBox.in_slice,startAt,pow_succ _ 18]

lemma mass_whole : ∀ᶠ n : ℕ in atTop, tiltMass n (growers n) ≤ 1 := by
  filter_upwards [mass_linear (v:=6) le_rfl] with n h
  rw [whole_band] at h
  exact h.2.trans (by norm_num [widthAt])

lemma late_subset (hp : p ∈ orchard n (primaryLevel l) j) (hh : p ∉ readySet n l j) :
    p ∈ lateThin n l := by
  obtain ⟨r,hr,hs⟩ := mem_biUnion.mp (mem_inter.mp hp).1
  refine mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hs,?_⟩⟩
  by_contra! ht
  exact hh (mem_filter.mpr ⟨hp,by rw [rightLabel,menu,fewest_len];exact min_eq_left ht⟩)

lemma late_card (n l j : ℕ) :
    (orchard n (primaryLevel l) j).card ≤ (readySet n l j).card + (lateThin n l).card := by
  refine (card_le_card ?_).trans (card_union_le ..)
  intro p hp
  exact mem_union.mpr (or_iff_not_imp_left.mpr (late_subset hp))

theorem sparse_lower (g : Global) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ l : ℕ in atTop, ∀ j : ℕ, 6 ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n →
      c*2^primaryLevel l*capacityAt n ≤ (readySet n l j).card * log n ^ 2 := by
  obtain ⟨c,hc,h⟩ := orchard_size g
  obtain ⟨C,hC,hh⟩ := sparse_full g
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [primary_grows.eventually h,eventually_ge_atTop 64,
    quota_grows.eventually (exp_gain (by positivity : 0 < c/2) C)] with l h1 hl h0
  intro j hj
  filter_upwards [h1 j hj,hh l hl,mass_whole,eventually_ge_atTop 2] with n ha hb hm hn ev
  have hv := capacity_nonneg hn ev
  have ht : (lateThin n l).card * log n ^ 2 ≤ C*2^sparsePower l*capacityAt n :=
    (hb ev _ (Subset.refl _)).trans (mul_le_of_le_one_right (by positivity) hm)
  have he : C*2^sparsePower l ≤ c/2*2^primaryLevel l := by
    have hw := mul_le_mul_of_nonneg_right h0 (by positivity : (0:ℝ) ≤ 2^sparsePower l)
    rw [mul_assoc (c/2),← pow_add] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by unfold sparsePower primaryLevel quota;omega)) (by positivity))
  have hc' : ((orchard n (primaryLevel l) j).card:ℝ) ≤
      (readySet n l j).card + ((lateThin n l).card:ℝ) := by exact_mod_cast late_card n l j
  linarith only [ha ev,ht,mul_le_mul_of_nonneg_right hc' (sq_nonneg (log n)),
    mul_le_mul_of_nonneg_right he hv]

#print axioms whole_band
#print axioms mass_whole
#print axioms late_subset
#print axioms late_card
#print axioms sparse_lower

end ZwsAudit.PrimeMark
end
