import ZwsCheckPrimeMarkMixedRule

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

def lowCount (z p : ℕ) := (Twins.hits (Nat.primesLE z) p).card
def binomialRule (j z : ℕ) := packetRule (retain (Nat.primesLE z) j)
def survivor (j z p : ℕ) := packet (retain (Nat.primesLE z) j) p

lemma primeLE_only (z : ℕ) : ∀ q ∈ Nat.primesLE z, Nat.Prime q :=
  fun _ h => (Nat.mem_primesLE.mp h).2

lemma small_mod (hz : 1 ≤ z) (hu : U ∈ retain (Nat.primesLE z) j) :
    modulus U ≤ z^j := by
  have hp := (Twins.selected ..).sub hu
  refine le_trans ?_ (Nat.pow_le_pow_right hz (mem_filter.mp hu).2)
  rw [modulus,← prod_const]
  exact Finset.prod_le_prod fun q hq => (Nat.mem_primesLE.mp (hp hq)).1

lemma binomial_ok (j z D : ℕ) : unitRule D (binomialRule j z) :=
  rule_ok D (Twins.unit ..)

lemma binomial_apply (hz : 1 ≤ z) (hh : z^j ≤ D) (p : ℕ) :
    stencil D (binomialRule j z) p = survivor j z p :=
  packet_stencil (primeLE_only z) (Twins.selected ..) (fun _ h => (small_mod hz h).trans hh) p

lemma sign_positive_card (hp : 0 < U.card) (j : ℕ) :
    partialSign U j = (-1:ℝ)^j * ((U.card-1).choose j) := by
  obtain ⟨q,hq⟩ := card_pos.mp hp
  have hv := sign_insert (notMem_erase q U) j
  rw [insert_erase hq,card_erase_of_mem hq] at hv
  exact hv

lemma survivor_formula (j z p : ℕ) :
    survivor j z p =
      if lowCount z p = 0 then 1 else (-1:ℝ)^j * ((lowCount z p-1).choose j) := by
  rw [survivor,retained_sign (primeLE_only z),lowCount]
  split
  · rename_i h
    rw [card_eq_zero.mp h,partial_empty]
  rename_i h
  exact sign_positive_card (Nat.pos_of_ne_zero h) _

lemma survivor_nn (hj : Even j) (z p : ℕ) : 0 ≤ survivor j z p := by
  rw [survivor_formula,hj.neg_one_pow]
  split <;> positivity

lemma survivor_zero (j z p : ℕ) :
    survivor j z p = 0 ↔ 1 ≤ lowCount z p ∧ lowCount z p ≤ j := by
  rw [survivor_formula]
  split
  · rename_i h
    simp [h]
  rename_i h
  constructor
  · intro hv
    by_contra! ht
    have hp := Nat.choose_pos (show j ≤ lowCount z p - 1 by omega)
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num) : (-1:ℝ)^j ≠ 0)
      (Nat.cast_ne_zero.mpr hp.ne')) hv
  · intro hh
    rw [Nat.choose_eq_zero_of_lt (by omega : lowCount z p - 1 < j)]
    simp

def survives (j z p : ℕ) : Prop := lowCount z p = 0 ∨ j < lowCount z p

theorem survivor_pos (hj : Even j) (z p : ℕ) : 0 < survivor j z p ↔ survives j z p := by
  have ht := survivor_nn hj z p
  rw [lt_iff_le_and_ne, and_iff_right ht,ne_comm,Ne,survivor_zero,survives]
  omega

#print axioms primeLE_only
#print axioms small_mod
#print axioms binomial_ok
#print axioms binomial_apply
#print axioms sign_positive_card
#print axioms survivor_formula
#print axioms survivor_nn
#print axioms survivor_zero
#print axioms survivor_pos

end ZwsAudit.PrimeMark
end
