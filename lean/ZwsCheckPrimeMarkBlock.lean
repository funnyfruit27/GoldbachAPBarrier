import ZwsCheckPrimeMarkBranches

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

def rented (n X R p : ℕ) : Prop := R^2 ≤ n ∧ R ∣ p ∧ beyond X (p/R)

lemma block_found (hg : Twins.both n z p) (hs : Squarefree p) (hb : num p ≤ B)
    (hx : 0 < X) (ht : X^B ≤ D) (hD : D ≤ Q) (hq : Q^4 ≤ n)
    (hd : d ∣ p) (hu : D < d) (hm : d ≤ Q) :
    ∃ A ∈ (later z n).powerset, ∃ W ∈ (later z n).powerset,
    ∃ r ∈ links Q D X (modulus A), A.card + W.card ≤ B ∧
      rented n X (modulus A*r*modulus W) p := by
  obtain ⟨r,hr,hl⟩ := find_large hx ht hs hg.1 hb hd hu
  let T := d.primeFactors
  let W := (p.primeFactors.filter (fun t => t ≤ X)) \ T
  let A := T.erase r
  have hT : T ⊆ p.primeFactors := rad_sub hd hg.1
  have hW : W ⊆ p.primeFactors := (sdiff_subset.trans (filter_subset ..))
  have hF := union_subset hT hW
  have ht' : p.primeFactors ⊆ later z n := by
    rw [← hit_full hg]
    exact filter_subset .. 
  have he : modulus A*r = d := by
    unfold A T modulus
    rw [prod_erase_mul _ _ hr,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)]
  have hrp := Nat.prime_of_mem_primeFactors hr
  have ha : 0 < modulus A := mod_pos fun _ h => Nat.prime_of_mem_primeFactors (mem_erase.mp h).2
  have hdis : Disjoint T W := disjoint_left.mpr fun t h h' => (mem_sdiff.mp h').2 h
  have hsz : T.card + W.card ≤ B := by
    rw [← card_union_of_disjoint hdis]
    exact (card_le_card hF).trans hb
  refine ⟨A,mem_powerset.mpr ((erase_subset ..).trans (hT.trans ht')),
    W,mem_powerset.mpr (hW.trans ht'),r,(link_iff ha).mpr ⟨hrp,hl,by rwa [he],by rwa [he]⟩,
    (Nat.add_le_add_right (card_le_card (erase_subset r T)) W.card).trans hsz,?_⟩
  have hs' : modulus A*r*modulus W = modulus (T ∪ W) := by
    rw [he,modulus,modulus,prod_union hdis]
    exact congrArg (fun u : ℕ => u * ∏ x ∈ W, x)
      (Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)).symm
  have hw : modulus W ≤ Q := by
    refine (multiply_small (V:=W) (B:=B) hx (fun q h => by
      have hh := (mem_sdiff.mp h).1
      exact (mem_filter.mp hh).2)
      (show W.card ≤ B by omega)).trans (ht.trans hD)
  refine ⟨?_,?_,?_⟩
  · rw [he]
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul hm hw) 2).trans ?_
    rw [← sq,← pow_mul]
    exact hq
  · rw [hs']
    exact (from_set hs hF).1
  rw [hs']
  refine large_after hs hF ?_
  intro q hq' hx'
  exact mem_union.mpr (or_iff_not_imp_left.mpr fun h =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨hq',hx'⟩,h⟩)

#print axioms block_found

end ZwsAudit.PrimeMark
end
