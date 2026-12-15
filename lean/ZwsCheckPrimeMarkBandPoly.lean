import ZwsCheckPrimeMarkMixedOld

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

def altZ (i k : ℕ) : ℤ :=
  if i = 0 then 1 else (-1:ℤ)^k * ((i-1).choose k)

def bandNumerator (i j : ℕ) : ℤ :=
  10*altZ i 1 + 10*altZ j 1 + 10*altZ (i+j) 2 +
  21*altZ i 2 + 5*altZ j 2 + 21*altZ i 3

def bandValue (i j : ℕ) : ℝ := (bandNumerator i j:ℝ)/77

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma band_table : ∀ i j : Fin 8, 9*i.val+11*j.val ≤ 65 →
    (0 ≤ bandNumerator i.val j.val ∧ bandNumerator i.val j.val ≤ 102) ∧
    (bandNumerator i.val j.val = 0 ↔
      (i.val = 1 ∧ (j.val = 1 ∨ j.val = 2)) ∨ (i.val = 2 ∧ j.val = 1) ∨
      (i.val = 7 ∧ j.val = 0)) := by decide +kernel

lemma band_range (h : 9*i + 11*j ≤ 65) :
    0 ≤ bandValue i j ∧ bandValue i j ≤ 102/77 := by
  have ⟨⟨hl,hu⟩,_⟩ := band_table ⟨i,by omega⟩ ⟨j,by omega⟩ h
  have ha : (0:ℤ) ≤ bandNumerator i j := hl
  have hb : bandNumerator i j ≤ (102:ℤ) := hu
  unfold bandValue
  constructor
  · exact div_nonneg (by exact_mod_cast ha) (by norm_num)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num)

lemma band_zeros (h : 9*i + 11*j ≤ 65) :
    bandValue i j = 0 ↔ (i = 1 ∧ (j = 1 ∨ j = 2)) ∨ (i = 2 ∧ j = 1) ∨
      (i = 7 ∧ j = 0) := by
  have ha := (band_table ⟨i,by omega⟩ ⟨j,by omega⟩ h).2
  simp only [bandValue,div_eq_zero_iff,Int.cast_eq_zero]
  simpa using ha

lemma partial_alt (U : Finset ℕ) (k : ℕ) :
    partialSign U k = (altZ U.card k : ℝ) := by
  rw [altZ]
  split
  · rename_i h
    rw [card_eq_zero.mp h,partial_empty,Int.cast_one]
  rename_i h
  rw [sign_positive_card (Nat.pos_of_ne_zero h)]
  push_cast
  rfl

#print axioms band_table
#print axioms band_range
#print axioms band_zeros
#print axioms partial_alt

end ZwsAudit.PrimeMark
end
