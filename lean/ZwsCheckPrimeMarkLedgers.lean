import ZwsCheckPrimeMarkRightTV
import ZwsCheckPrimeMarkRichLow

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

def fullKeys (n l j : ℕ) :=
  (listRight n l j (quota l)).filter (fun V => V.card = quota l)
def lowScore (n l j : ℕ) := netRight n l (quota l) (shortGroup n l j)
def highLoss (n l j : ℕ) (V : Finset ℕ) := -netRight n l (quota l) (highGroup n l j) V
def lot (n l j : ℕ) := stripRight n l (quota l) (readySet n l j)
def scaledLot (n l j : ℕ) (V : Finset ℕ) := (lot n l j V).card * log n ^ 2
def lowCharge (n l j : ℕ) (V : Finset ℕ) :=
  ∑ p ∈ stripRight n l (quota l) (shortGroup n l j) V, max (-gain n l p) 0
def ledgerGap (n l j : ℕ) (V : Finset ℕ) := |highLoss n l j V - lowScore n l j V|

lemma full_active (hl : 64 ≤ l) (n j : ℕ) :
    fullKeys n l j ⊆ activeRight n l j (quota l) := by
  intro V hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨ha,?_⟩
  have ht : 0 < quota l := by unfold quota;omega
  rintro rfl
  rw [card_empty] at hb
  omega

lemma right_pair (n l j : ℕ) (V : Finset ℕ) :
    lowScore n l j V - highLoss n l j V = netRight n l (quota l) (bin n l j) V := by
  have ht := sum_filter_add_sum_filter_not (stripRight n l (quota l) (bin n l j) V)
    (fun p => num p ≤ 4*l) (gain n l)
  unfold lowScore highLoss netRight shortGroup highGroup stripRight
  unfold stripRight at ht
  rw [sub_neg_eq_add,filter_filter,filter_filter]
  rw [filter_filter,filter_filter] at ht
  simpa only [and_comm] using ht

lemma sum_ledgers (hl : 64 ≤ l) (n j : ℕ) :
    (∑ V ∈ fullKeys n l j, ledgerGap n l j V) ≤ wobble n l j (quota l) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (full_active hl n j)
    (fun V _ _ => abs_nonneg (netRight n l (quota l) (bin n l j) V)))
  exact le_of_eq (sum_congr rfl fun V _ => by rw [ledgerGap,abs_sub_comm,right_pair])

lemma lot_total (hy : 65536 ≤ cut n 6) (hl : 4 ≤ l) (j : ℕ) :
    ∑ V ∈ fullKeys n l j, scaledLot n l j V = (readySet n l j).card * log n^2 := by
  rw [show (∑ V ∈ fullKeys n l j, scaledLot n l j V) =
    ∑ V ∈ fullKeys n l j, ∑ _p ∈ lot n l j V, log n^2 by simp only [sum_const,nsmul_eq_mul,scaledLot]]
  unfold lot stripRight
  rw [sum_fiberwise_eq_sum_filter]
  have ht : ∀ p ∈ readySet n l j, rightLabel n l (quota l) p ∈ fullKeys n l j := by
    intro p hp
    have hh := (mem_filter.mp (contained hy hl j (mem_filter.mp hp).1)).1
    exact mem_filter.mpr ⟨mem_image_of_mem _ hh,(mem_filter.mp hp).2⟩
  rw [filter_true_of_mem ht,sum_const,nsmul_eq_mul]

lemma expense_all (n l j : ℕ) :
    (∑ V ∈ fullKeys n l j, lowCharge n l j V) ≤
      -∑ p ∈ (shortGroup n l j).filter (fun p => gain n l p < 0), gain n l p := by
  have hh : shortGroup n l j ⊆ bin n l j := filter_subset ..
  have hx := right_fibers (quota l) hh (fun p => max (-gain n l p) 0)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun V _ _ => sum_nonneg (fun _ _ => le_max_right _ _))) ?_
  unfold lowCharge
  rw [hx,sum_filter,← sum_neg_distrib]
  refine le_of_eq (sum_congr rfl fun p _ => ?_)
  by_cases ht : gain n l p < 0
  · rw [ite_eq_left ht,max_eq_left (neg_nonneg.mpr ht.le)]
  rw [ite_eq_right ht,max_eq_right (neg_nonpos.mpr (le_of_not_gt ht)),neg_zero]

#print axioms full_active
#print axioms right_pair
#print axioms sum_ledgers
#print axioms lot_total
#print axioms expense_all

end ZwsAudit.PrimeMark
end
