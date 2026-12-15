import ZwsCheckTwinsGlue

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

lemma prime_at (z : ℕ) : ∀ q ∈ Cap.primesTo z, Nat.Prime q :=
  fun _ hp => (mem_filter.mp hp).2

lemma up_to (hy : z ≤ y) : Cap.primesTo z ⊆ Cap.primesTo y :=
  filter_subset_filter _ (Icc_subset_Icc le_rfl hy)

lemma together (hy : z ≤ y) : later z y ∪ Cap.primesTo z = Cap.primesTo y :=
  sdiff_union_of_subset (up_to hy)

lemma separate (z y : ℕ) : Disjoint (later z y) (Cap.primesTo z) :=
  disjoint_left.mpr fun _ hs ht => (Finset.mem_sdiff.mp hs).2 ht

def survival (z p : ℕ) : ℝ := if beyond z p then 1 else 0

lemma as_clean (z p : ℕ) : witness (Cap.primesTo z) p = survival z p := by
  simp only [witness,pass_iff,survival]

lemma cleaned (hy : z ≤ y) (p : ℕ) :
    survival y p = witness (later z y) p * survival z p := by
  rw [← as_clean y,← as_clean z]
  conv_lhs => rw [← together hy]
  simp only [witness,hits,filter_union,Finset.union_eq_empty]
  have ha (S T : Finset ℕ) :
      (if S = ∅ ∧ T = ∅ then (1:ℝ) else 0) =
      (if S = ∅ then 1 else 0) * (if T = ∅ then 1 else 0) := by
    by_cases hs : S = ∅ <;> by_cases ht : T = ∅ <;> simp [hs,ht]
  exact ha _ _

def openPrimes (z p : ℕ) := p.primeFactors.filter (fun q => z < q)
def spanCost (z p : ℕ) := (2:ℝ)^(openPrimes z p).card

lemma room_le (z p : ℕ) : (openPrimes z p).card ≤ num p := card_le_card (filter_subset ..)
lemma span_nn (z p : ℕ) : 0 ≤ spanCost z p := by unfold spanCost;positivity

lemma room_split (hp : 0 < p) (hy : z ≤ y) :
    openPrimes z p = openPrimes y p ∪ hits (later z y) p := by
  ext q
  rw [openPrimes,mem_filter,mem_union,openPrimes,mem_filter,hits,mem_filter,in_later,Nat.mem_primeFactors]
  by_cases hq : q.Prime <;> by_cases hd : q ∣ p <;> simp [hq,hd,hp.ne']
  omega

lemma span_mul (hp : 0 < p) (hy : z ≤ y) :
    spanCost y p * (2:ℝ)^(hits (later z y) p).card = spanCost z p := by
  have hd : Disjoint (openPrimes y p) (hits (later z y) p) := by
    refine disjoint_left.mpr fun q hq hu => ?_
    exact (mem_filter.mp hq).2.not_ge (in_later.mp (mem_filter.mp hu).1).2.2
  rw [spanCost,spanCost,room_split hp hy,card_union_of_disjoint hd,pow_add]

#print axioms cleaned
#print axioms room_split
#print axioms span_mul

end ZwsAudit.Twins
end
