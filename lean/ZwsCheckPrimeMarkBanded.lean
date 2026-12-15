import ZwsCheckPrimeMarkVariable
import ZwsCheckPrimeMarkReserve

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

def shortCut (n l : ℕ) := ceilingAt n (secondLevel l)
def bin (n l j : ℕ) := kept n (primaryLevel l) j (start n) (stop n)
def gain (n l p : ℕ) := interaction n (shortCut n l) false p
def collective (n l j : ℕ) := ∑ p ∈ bin n l j, gain n l p

lemma range_short (hl : 4 ≤ l) (hz : 4 ≤ cut n (secondLevel l)) :
    1 ≤ shortCut n l ∧ shortCut n l ≤ standard n ∧
      cut n (factorLevel l)^(4*l) ≤ shortCut n l := by
  have hh : 6 ≤ secondLevel l := by unfold secondLevel;omega
  have hy := (cut_dec n hh)
  obtain ⟨h1,h2,_⟩ := scale_safe hh hz
  refine ⟨(by omega : 1 ≤ cut n 6).trans h1,h2, le_trans ?_ h1⟩
  have hv : 4*l ≤ 2^l := by
    clear * - hl
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ l h ih =>
      rw [pow_succ]
      omega
  have he : factorLevel l ≤ secondLevel l := by unfold factorLevel secondLevel;omega
  have ht : 1 ≤ cut n (factorLevel l) :=
    le_trans (by omega : 1 ≤ cut n (secondLevel l)) (cut_dec n he)
  by_contra! h
  refine (brackets n 6).2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt h) _).trans ?_)
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right ht ?_).trans (brackets n (factorLevel l)).1
  rw [factorLevel,pow_add]
  exact Nat.mul_le_mul_right _ hv

theorem self_transfer (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      |(n:ℝ)*centralMass n - (opportunity n (start n) (stop n) + collective n l j)| ≤
        ε*capacityAt n := by
  obtain ⟨C,_,hc⟩ := Crown.signed_rate g
  obtain ⟨K,_,hk⟩ := wide_rate g
  have hd : 0 < ε/2 := by positivity
  filter_upwards [primary_grows.eventually (Crown.rate_small (C+K) hd),
    primary_grows.eventually (eventually_ge_atTop 30),eventually_ge_atTop 4] with l h1 h2 hl
  filter_upwards [hc _ h2,hk _ _ h2 (level_spare l)] with j h3 h4
  filter_upwards [h3,h4,eventually_ge_atTop 4096,compress (by omega : 4 ≤ primaryLevel l) hd,
    cut_ge_nat (secondLevel l) 4,logNatTop.eventually (eventually_gt_atTop 0)]
    with n ha hb hn ht hz hx ev
  have hn1 : 1 ≤ n := by omega
  have hd' : rangeAt n (secondLevel l) (shortCut n l) :=
    wide_ok (by unfold secondLevel;omega) (by omega)
  have hs := ha ev _ _ (full n)
  have hp := paired_diff hn hx (by omega : 1 ≤ cut n (secondLevel l))
    (in_range hd' false) (hb ev _ _ (full n))
  have hw := ht ev _ _ (full n) j (shortCut n l) false
  rw [Strip.estimate,total_pair hn1] at hs
  rw [abs_sub_comm] at hp
  have hu := (abs_sub_le _ _ _).trans (add_le_add hp hw)
  change |(n:ℝ) * centralMass n - (opportunity n (start n) (stop n) +
    dot n (primaryLevel l) j (start n) (stop n) (shortCut n l) false)| ≤ _
  refine (abs_sub_le _ (opportunity n (start n) (stop n) +
    tally n (primaryLevel l) j (start n) (stop n)) _).trans ?_
  rw [add_sub_add_left_eq_sub]
  refine (add_le_add hs hu).trans ?_
  have hz1 := mul_le_mul_of_nonneg_right h1.le (capacity_nonneg (by omega : 2 ≤ n) ev)
  linarith only [hz1]

#print axioms range_short
#print axioms self_transfer

end ZwsAudit.PrimeMark
end
