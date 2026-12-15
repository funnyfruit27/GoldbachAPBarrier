import ZwsCheckPrimeMarkRightTV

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

def unlisted (n l j : ℕ) := (bin n l j).filter (fun p => beyond (rightCut n l) (n-p))
def unlistedNet (n l j : ℕ) := ∑ p ∈ unlisted n l j, gain n l p

lemma no_label (hp : p ∈ bin n l j) (hk : 0 < k) :
    rightLabel n l k p = ∅ ↔ beyond (rightCut n l) (n-p) := by
  have hx : node n (primaryLevel l) (n-p) := node_at (full n) hp true
  exact menu_empty hx.1 hk

lemma empty_ledger (hk : 0 < k) (n l j : ℕ) :
    |collective n l j - unlistedNet n l j| ≤ wobble n l j k := by
  have he : ∑ V ∈ activeRight n l j k, netRight n l k (bin n l j) V =
      ∑ p ∈ (bin n l j).filter (fun p => ¬ beyond (rightCut n l) (n-p)), gain n l p := by
    unfold netRight stripRight
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    rw [mem_filter,mem_filter,activeRight,mem_filter]
    refine and_congr_right fun hp => ?_
    rw [and_iff_right (show rightLabel n l k p ∈ listRight n l j k from mem_image_of_mem _ hp)]
    exact not_congr (no_label hp hk)
  have hh := sum_filter_add_sum_filter_not (bin n l j) (fun p => beyond (rightCut n l) (n-p))
    (gain n l)
  rw [unlistedNet,unlisted,collective,← hh,add_sub_cancel_left,← he]
  exact abs_sum_le_sum_abs ..

theorem one_side_localized (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      |unlistedNet n l j - (n*centralMass n - 1/4 * capacityAt n)| ≤ ε * capacityAt n := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨C,_,h⟩ := right_total g
  filter_upwards [h,self_transfer g hd,eventually_ge_atTop 1,
    residue_grows.eventually (Crown.rate_small C hd)] with l h1 h2 hl h3
  filter_upwards [h1,h2] with j h4 h5
  filter_upwards [h4,h5,eventually_ge_atTop 2,opportunity_precision hd] with n ha hb hn hc ev
  have hx := ((empty_ledger zero_lt_one n l j).trans (ha ev _ hl)).trans
    (mul_le_mul_of_nonneg_right h3.le (capacity_nonneg hn ev))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp (hb ev),abs_le.mp (hc ev)]

theorem one_side_needed (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      centralMass n ≤ ZwsAudit.threshold n → (1/4-ε)*capacityAt n ≤ -unlistedNet n l j := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [one_side_localized g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,mass_decays hd] with n ha hb ev hm
  have ht := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n (α:=ℝ))).trans (hb ev).le
  linarith only [ht,(abs_le.mp (ha ev)).2]

#print axioms no_label
#print axioms empty_ledger
#print axioms one_side_localized
#print axioms one_side_needed

end ZwsAudit.PrimeMark
end
