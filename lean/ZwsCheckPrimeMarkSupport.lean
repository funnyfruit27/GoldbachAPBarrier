import ZwsCheckPrimeMarkFour
import ZwsCheckPrimeMarkTax

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

def beyondThree (n p : ℕ) : Prop :=
  3 ≤ (marked (standard n) p).card ∧ 4 ≤ num p

def retained (n D p : ℕ) := if beyondThree n p then balance n D p else 0

def cutTax (n D p : ℕ) :=
  if beyond D p then fare D (standard n) p * log n ^ 2 else 0

lemma empty_count (hp : 0 < p) :
    (marked D p).card = 0 ↔ beyond D p := by
  rw [card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h r hr hd
    exact lt_of_not_ge fun hu => h r ((small_mem hp).mpr ⟨hr,hd,hu⟩)
  intro h r hr
  obtain ⟨h1,h2,h3⟩ := (small_mem hp).mp hr
  exact (h r h1 h2).not_ge h3

lemma tax_nn (n D p : ℕ) : 0 ≤ cutTax n D p := by
  unfold cutTax
  split
  · exact mul_nonneg (fare_nn ..) (sq_nonneg _)
  exact le_rfl

lemma no_tags (hn : 4096 ≤ n) (hp : 0 < p) (ht : p ≤ n)
    (hQ : standard n ≤ D^2) (hb : beyond D p) :
    -balance n D p ≤ cutTax n D p := by
  rw [balance,adjust,(empty_count hp).mpr hb,Nat.cast_zero,sub_zero,one_mul,modelValue,
    ← neg_mul,cutTax,ite_eq_left hb,sq,← mul_assoc]
  have he := (rim_loss hp (standard_upper hn).2 hQ hb).trans
    (mul_le_mul_of_nonneg_left (log_order ht) (fare_nn ..))
  exact mul_le_mul he (log_order (Nat.sub_le n p)) (log_nn _) (mul_nonneg (fare_nn ..) (log_nn _))

theorem pointwise (hn : 4096 ≤ n) (hD : D ≤ standard n)
    (hQ : standard n ≤ D^2) (hw : Piece n a b) (hp : p ∈ kept n i j a b) :
    retained n D p ≤ balance n D p + cutTax n D p := by
  have hv : node n i p := node_at hw hp false
  rw [retained]
  split
  · exact le_add_of_nonneg_right (tax_nn ..)
  rename_i hx
  by_cases ht : beyond D p
  · linarith only [no_tags hn hv.1 hv.2.1 hQ ht]
  have hle : 1 ≤ (marked D p).card := Nat.one_le_iff_ne_zero.mpr (mt (empty_count hv.1).mp ht)
  have he : 0 ≤ balance n D p := by
    rw [balance,adjust,modelValue]
    rcases hle.eq_or_lt with h|h
    · rw [← h,Nat.cast_one,sub_self,zero_mul]
    have hh : plain (standard n) p ≤ 0 := le_of_not_gt fun h1 =>
      hx (shape hn hD hw hp ⟨h,h1⟩)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))
      (mul_nonpos_of_nonpos_of_nonneg hh (log_nn _))
  exact add_nonneg he (tax_nn ..)

theorem signed_sum (hn : 4096 ≤ n) (hD : D ≤ standard n)
    (hQ : standard n ≤ D^2) (hw : Piece n a b) (i j : ℕ) :
    ∑ p ∈ kept n i j a b, retained n D p ≤ adjustedSum n i j a b D +
      ∑ p ∈ kept n i j a b, cutTax n D p := by
  rw [adjustedSum,← sum_add_distrib]
  exact sum_le_sum fun _ hp => pointwise hn hD hQ hw hp

#print axioms empty_count
#print axioms tax_nn
#print axioms no_tags
#print axioms pointwise
#print axioms signed_sum

end ZwsAudit.PrimeMark
end
