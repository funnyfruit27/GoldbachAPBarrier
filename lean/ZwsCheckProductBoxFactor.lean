import ZwsCheckProductBoxBand

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

lemma part_low (_hy : 10 ≤ y) (hr : r ∈ sliceAt y 9) (hs : s ∈ sliceAt y 11) :
    (y:ℝ)^42 ≤ partAt y r s := by
  have h1 := (in_slice.mp hr).1.pos
  have h2 := (in_slice.mp hs).1.pos
  refine (le_div_iff₀ (by positivity : (0:ℝ) < (r*s:ℕ))).mpr ?_
  have hx : y^42 * (r*s) ≤ sizeAt y := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (in_slice.mp hr).2.2 (in_slice.mp hs).2.2)).trans_eq ?_
    rw [← pow_add,← pow_add]
    rfl
  exact_mod_cast hx

lemma part_high (hr : r ∈ sliceAt y 9) (hs : s ∈ sliceAt y 11) :
    partAt y r s ≤ sizeAt y := by
  have h1 := (in_slice.mp hr).1.pos
  have h2 := (in_slice.mp hs).1.pos
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_pos h1 h2)

lemma slice_gt_one (hy : 10 ≤ y) {d : ℕ} (hp : p ∈ sliceAt y d) :
    1 < p := lt_of_le_of_lt (one_le_pow₀ (by omega)) (in_slice.mp hp).2.1

lemma part_steps (hy : 10 ≤ y) (he : eligible y r s t) :
    y < r ∧ r < s ∧ s < t ∧ y^42 < t := by
  obtain ⟨hr,hs,ht⟩ := he
  have h0 : 1 ≤ y := by omega
  have h1 := part_low hy hr hs
  have h2 := (ZwsAudit.in_box ((show 0 ≤ (y:ℝ)^42 by positivity).trans h1)).mp ht
  have h3 : (0:ℝ) ≤ partAt y r s := by unfold partAt;positivity
  have h4 : y^42 < t := by
    exact_mod_cast (show (y:ℝ)^42 < t by linarith only [h1,h2.2.1,h3])
  exact ⟨(Nat.le_self_pow (by decide : (9:ℕ) ≠ 0) y).trans_lt (in_slice.mp hr).2.1,
    ((in_slice.mp hr).2.2.trans (Nat.pow_le_pow_right h0 (by decide))).trans_lt
      (in_slice.mp hs).2.1,
    ((in_slice.mp hs).2.2.trans (Nat.pow_le_pow_right h0 (by decide))).trans_lt h4,h4⟩

#print axioms part_low
#print axioms part_high
#print axioms part_steps

end ZwsAudit.ProductBox
end
