import ZwsCheckPrimeMarkLedgers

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

def alignedLot (n l j : ℕ) (δ : ℝ) (V : Finset ℕ) :=
  0 < scaledLot n l j V ∧ scaledLot n l j V / 8 ≤ lowScore n l j V ∧
    ledgerGap n l j V ≤ δ * lowScore n l j V
def overlap (n l j : ℕ) (δ : ℝ) := (fullKeys n l j).filter (alignedLot n l j δ)
def overlapYield (n l j : ℕ) (δ : ℝ) := ∑ V ∈ overlap n l j δ, scaledLot n l j V

lemma local_credit (hl : 4 ≤ l) (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hd : 4 ≤ cut n (secondLevel l))
    (hL : 2*log 4 ≤ log n) (V : Finset ℕ) :
    scaledLot n l j V / 4 ≤ lowScore n l j V + lowCharge n l j V := by
  let q := stripRight n l (quota l) (shortGroup n l j) V
  have hs : lot n l j V ⊆ q :=
    filter_subset_filter _ ((ready_sub hy hl j).trans (filter_subset ..))
  have hu : 6 ≤ primaryLevel l := by unfold primaryLevel;omega
  obtain ⟨hD,hQ,_⟩ := range_short hl hd
  change _ ≤ (∑ p ∈ q, gain n l p) + ∑ p ∈ q, max (-gain n l p) 0
  rw [← sum_add_distrib,scaledLot,mul_div_assoc,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => ?_))
  · intro p hp
    have hx := orchard_value hy hu hj hz hL hD hQ (mem_filter.mp (mem_filter.mp hp).1).1
    exact hx.trans (le_add_of_nonneg_right (le_max_right ..))
  linarith only [le_max_left (-gain n l p) (0:ℝ)]

lemma lot_gap {a x y t : ℝ} (hd : 0 < δ) (hx : a/4 ≤ x+y)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hn : ¬ (0 < a ∧ a/8 ≤ x ∧ t ≤ δ*x)) :
    a ≤ 8*y + (8/δ)*t := by
  by_cases ha : 0 < a
  · by_cases he : a/8 ≤ x
    · have hh : δ*x < t := lt_of_not_ge fun hc => hn ⟨ha,he,hc⟩
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_right he hd.le,hh]
    exact le_add_of_le_of_nonneg (by linarith only [hx,he]) (by positivity)
  exact (le_of_not_gt ha).trans (by positivity)

lemma lost_price (hl : 64 ≤ l) (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hd : 4 ≤ cut n (secondLevel l))
    (hL : 2*log 4 ≤ log n) (hc : 0 < δ) :
    (readySet n l j).card * log n ^ 2 ≤
      overlapYield n l j δ + (8 * ∑ V ∈ fullKeys n l j, lowCharge n l j V) +
        (8/δ) * wobble n l j (quota l) := by
  have hl' : 4 ≤ l := by omega
  rw [← lot_total hy hl' j]
  have hh := sum_filter_add_sum_filter_not (fullKeys n l j) (alignedLot n l j δ) (scaledLot n l j)
  rw [← hh]
  change overlapYield n l j δ + _ ≤ _
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (sum_ledgers hl n j) (by positivity : 0 ≤ 8/δ)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  have h0 (V : Finset ℕ) : 0 ≤ lowCharge n l j V := sum_nonneg fun _ _ => le_max_right ..
  have h1 (V : Finset ℕ) : 0 ≤ ledgerGap n l j V := abs_nonneg _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun V => ¬ alignedLot n l j δ V) (fullKeys n l j)) (fun V _ _ =>
    add_nonneg (mul_nonneg (by norm_num) (h0 V)) (mul_nonneg (by positivity) (h1 V))))
  exact sum_le_sum fun V hv => lot_gap hc (local_credit hl' hy hj hz hd hL V)
    (h0 V) (h1 V) (mem_filter.mp hv).2

#print axioms local_credit
#print axioms lot_gap
#print axioms lost_price

end ZwsAudit.PrimeMark
end
