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

def activeWindow (n y : ℕ) := 10 ≤ y ∧ y^64 ≤ n ∧ n ≤ y^65

def bandHits (y k p : ℕ) := Twins.hits (ProductBox.sliceAt y k) p

lemma active_old (hy : 10 ≤ y) (h : ProductBox.corridor y n) : activeWindow n y := by
  refine ⟨hy,ProductBox.room_lower h,h.2.trans ?_⟩
  exact (Nat.mul_le_mul_right _ hy).trans_eq (by unfold ProductBox.sizeAt; exact (pow_succ' y 64).symm)

lemma active_default : ∀ᶠ n : ℕ in atTop, activeWindow n (Twins.cut n 6) := by
  filter_upwards [cut_ge_nat 6 (2^64)] with n hn
  set y := Twins.cut n 6
  obtain ⟨h1,h2⟩ := Twins.brackets n 6
  change y^64 ≤ n at h1
  change n < (y+1)^64 at h2
  refine ⟨by omega,h1,h2.le.trans ?_⟩
  calc
    (y+1)^64 ≤ (2*y)^64 := Nat.pow_le_pow_left (by omega) _
    _ = 2^64*y^64 := mul_pow ..
    _ ≤ y*y^64 := Nat.mul_le_mul_right _ hn
    _ = y^65 := (pow_succ' y 64).symm

lemma band_prime (y k : ℕ) : ∀ q ∈ ProductBox.sliceAt y k, Nat.Prime q :=
  fun _ h => (ProductBox.in_slice.mp h).1

lemma band_disjoint (hy : 1 ≤ y) :
    Disjoint (ProductBox.sliceAt y 9) (ProductBox.sliceAt y 11) := by
  refine disjoint_left.mpr fun q h1 h2 => ?_
  exact (not_lt_of_ge ((ProductBox.in_slice.mp h1).2.2.trans
    (Nat.pow_le_pow_right hy (by decide : 10 ≤ 11)))) (ProductBox.in_slice.mp h2).2.1

lemma both_hit (hy : 1 ≤ y) (p : ℕ) :
    Disjoint (bandHits y 9 p) (bandHits y 11 p) :=
  Disjoint.mono (filter_subset ..) (filter_subset ..) (band_disjoint hy)

lemma band_low (y k p : ℕ) :
    y^(k*(bandHits y k p).card) ≤ modulus (bandHits y k p) := by
  rw [pow_mul,modulus,← prod_const]
  exact Finset.prod_le_prod fun _ h => (ProductBox.in_slice.mp (mem_filter.mp h).1).2.1.le

lemma band_budget (ha : activeWindow n y) (hp : 0 < p) (hn : p ≤ n) :
    9*(bandHits y 9 p).card + 11*(bandHits y 11 p).card ≤ 65 := by
  have hy : 1 ≤ y := le_trans (by decide) ha.1
  have hw : ∀ q ∈ bandHits y 9 p ∪ bandHits y 11 p, Nat.Prime q := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact band_prime y 9 q (mem_filter.mp h).1
    exact band_prime y 11 q (mem_filter.mp h).1
  have hh := (mod_dvd (n:=p) hw).mpr (by
    intro q hq
    rcases mem_union.mp hq with h|h <;> exact (mem_filter.mp h).2)
  have hq := (Nat.le_of_dvd hp hh).trans (hn.trans ha.2.2)
  rw [modulus,prod_union (both_hit hy p)] at hq
  have hb := Nat.mul_le_mul (band_low y 9 p) (band_low y 11 p)
  rw [← pow_add] at hb
  exact (Nat.pow_le_pow_iff_right (le_trans (by decide : 2 ≤ 10) ha.1)).mp (hb.trans hq)

#print axioms active_old
#print axioms active_default
#print axioms band_prime
#print axioms band_disjoint
#print axioms both_hit
#print axioms band_low
#print axioms band_budget

end ZwsAudit.PrimeMark
end
