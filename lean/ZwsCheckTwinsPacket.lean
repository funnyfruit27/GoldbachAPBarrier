import ZwsCheckTwinsControlled

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

abbrev Basket := Finset (Finset ℕ)
variable {A B : Basket}

def valid (A : Basket) (W : Finset ℕ) := A ⊆ W.powerset

def retain (W : Finset ℕ) (s : ℕ) := W.powerset.filter fun V => V.card ≤ s

def glued (A B : Basket) : Basket := (A ×ˢ B).image fun t => t.1 ∪ t.2

def parity (V : Finset ℕ) := (-1:ℝ)^V.card

def packet (A : Basket) (p : ℕ) :=
  ∑ V ∈ A, parity V * divides (modulus V) p

lemma selected (W : Finset ℕ) (s : ℕ) : valid (retain W s) W := filter_subset _ _

lemma unit (W : Finset ℕ) (s : ℕ) : ∅ ∈ retain W s := by simp [retain]

lemma valid.sub (ha : valid A U) (hv : V ∈ A) : V ⊆ U := mem_powerset.mp (ha hv)

lemma packet_sum (hw : ∀ q ∈ W, Nat.Prime q) (ha : valid A W) (p : ℕ) :
    packet A p = ∑ V ∈ A.filter (fun V => V ⊆ hits W p), parity V := by
  rw [packet,sum_filter]
  refine sum_congr rfl fun V hv => ?_
  have hu := ha.sub hv
  have hh : modulus V ∣ p ↔ V ⊆ hits W p := by
    rw [mod_dvd (fun q hq => hw q (hu hq))]
    exact ⟨fun ht q hq => mem_filter.mpr ⟨hu hq,ht _ hq⟩,
      fun ht _ hq => (mem_filter.mp (ht hq)).2⟩
  simp [divides,hh]

lemma packet_bound (hw : ∀ q ∈ W, Nat.Prime q) (ha : valid A W) (p : ℕ) :
    |packet A p| ≤ (2:ℝ)^(hits W p).card := by
  have hh : A.filter (fun V => V ⊆ hits W p) ⊆ (hits W p).powerset :=
    fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  rw [packet_sum hw ha]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [parity,abs_pow,abs_neg,abs_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
  have ht := card_le_card hh
  rw [card_powerset] at ht
  exact_mod_cast ht

#print axioms packet_sum
#print axioms packet_bound

end ZwsAudit.Twins
end
