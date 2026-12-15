import ZwsCheckPrimeMarkRightRate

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

def listRight (n l j k : ℕ) := (bin n l j).image (rightLabel n l k)
def activeRight (n l j k : ℕ) := (listRight n l j k).filter (fun V => V ≠ ∅)
def stripRight (n l k : ℕ) (U V : Finset ℕ) := U.filter fun p => rightLabel n l k p = V
def netRight (n l k : ℕ) (U V : Finset ℕ) := ∑ p ∈ stripRight n l k U V, gain n l p
def wobble (n l j k : ℕ) :=
  ∑ V ∈ activeRight n l j k, |netRight n l k (bin n l j) V|
def align (n l j k : ℕ) (V : Finset ℕ) : ℝ :=
  if V = ∅ then 0 else if 0 ≤ netRight n l k (bin n l j) V then 1 else -1

lemma align_ranked (n l j k : ℕ) : ranked (align n l j k) := by
  refine ⟨by simp [align],fun V => ?_⟩
  unfold align
  split
  · norm_num
  split <;> norm_num

lemma right_fibers (k : ℕ) (hu : U ⊆ bin n l j) (f : ℕ → ℝ) :
    ∑ V ∈ listRight n l j k, ∑ p ∈ stripRight n l k U V, f p = ∑ p ∈ U, f p := by
  unfold stripRight
  exact sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem _ (hu hp)) f

lemma exact_wobble (n l j k : ℕ) :
    wobble n l j k = rightSurvey n l j k (align n l j k) := by
  rw [wobble,activeRight,sum_filter,rightSurvey,
    ← right_fibers k (Subset.refl (bin n l j))]
  refine sum_congr rfl fun V _ => ?_
  have hx : (∑ p ∈ stripRight n l k (bin n l j) V,
      align n l j k (rightLabel n l k p) * gain n l p) =
      align n l j k V * netRight n l k (bin n l j) V := by
    rw [netRight,mul_sum]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [hx]
  by_cases he : V = ∅
  · simp [he,align]
  rw [ite_eq_left he,align,ite_eq_right he]
  split
  · rename_i h;rw [abs_of_nonneg h,one_mul]
  rename_i h;rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

theorem right_total (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ k : ℕ, k ≤ l →
        wobble n l j k ≤ C*Crown.unitRate (residueLevel l)*capacityAt n := by
  obtain ⟨C,hC,h⟩ := right_rate g
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj] with n ha ev k hk
  rw [exact_wobble]
  exact (le_abs_self _).trans (ha ev k hk _ (align_ranked n l j k))

#print axioms align_ranked
#print axioms right_fibers
#print axioms exact_wobble
#print axioms right_total

end ZwsAudit.PrimeMark
end
