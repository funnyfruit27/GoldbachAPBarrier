import ZwsCheckPrimeMarkKeySize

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

def unseen (n l j : ℕ) :=
  (bin n l j).filter (fun p => beyond (baseCut n l) p ∧ beyond (baseCut n l) (n-p))
def unseenNet (n l j : ℕ) := ∑ p ∈ unseen n l j, modelValue n p

lemma key_as_rough (hh : 0 < h) (hk : 0 < k) (n l j : ℕ) :
    centerLoad n l j h k = unseenNet n l j := by
  unfold centerLoad loadAt unseenNet
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [fiber,unseen,mem_filter,mem_filter]
  exact and_congr_right fun hp => empty_iff hp hh hk

theorem unseen_law (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      |(-unseenNet n l j) - (1/4*capacityAt n - n*centralMass n)| ≤ ε*capacityAt n := by
  filter_upwards [localization g he,eventually_ge_atTop 2] with l hl hl0
  filter_upwards [hl] with j hj
  filter_upwards [hj] with n ha ev
  have hx := ha ev 1 1 hl0
  rw [key_as_rough (by decide) (by decide)] at hx
  have ht : |unseenNet n l j - (n*centralMass n - 1/4 * capacityAt n)| ≤ ε*capacityAt n :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans hx
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [ht]

theorem unseen_required (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      centralMass n ≤ ZwsAudit.threshold n →
        (1/4-ε)*capacityAt n ≤ -unseenNet n l j ∧
        -unseenNet n l j ≤ (1/4+ε)*capacityAt n := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [unseen_law g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,mass_decays hd,eventually_ge_atTop 2] with n ha hb hn ev hm
  have ht := abs_le.mp (ha ev)
  have hh := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n (α:=ℝ))).trans (hb ev).le
  have hp : 0 ≤ n * centralMass n := by
    rw [← total_pair (by omega : 1 ≤ n),half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  constructor <;> linarith only [ht,hh,hp]

def RemainingUnseen : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ l : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      -unseenNet n l j < (1/4-ε)*capacityAt n

theorem via_unseen (g : Global) (h : RemainingUnseen) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨ε,he,h0⟩ := h
  obtain ⟨l,hl,h1⟩ := (h0.and_eventually (unseen_required g he)).exists
  obtain ⟨j,hj,h2⟩ := (hl.and_eventually h1).exists
  filter_upwards [hj,h2] with n h3 h4 ev hg
  exact lt_of_not_ge fun hm => (h3 ev hg).not_ge (h4 ev hm).1

#print axioms key_as_rough
#print axioms unseen_law
#print axioms unseen_required
#print axioms via_unseen

end ZwsAudit.PrimeMark
end
