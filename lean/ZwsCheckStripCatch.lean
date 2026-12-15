import ZwsCheckStripSlices

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem caught (hR : 1 ≤ R) (hu : R ≤ Q)
    (hp : 0 < p) (hx : p ≤ n) (hs : Squarefree p) (hb : beyond z p)
    (h : ¬ separated Q R p) :
    ∃ V ∈ (later z n).powerset, ∃ q ∈ options Q R (modulus V) z, modulus V*q ∣ p := by
  unfold separated at h
  push Not at h
  obtain ⟨d,hd,h1,h2⟩ := h
  have hd1 := Nat.pos_of_mem_divisors hd
  have hdp := Nat.dvd_of_mem_divisors hd
  have hd2 := (Nat.le_of_dvd hp hdp).trans hx
  have ht : d ≠ 1 := by intro he;rw [he,one_mul] at h2;omega
  obtain ⟨q,hq,hv⟩ := Nat.exists_prime_and_dvd ht
  have hq1 := Nat.mem_primeFactors.mpr ⟨hq,hv,hd1.ne'⟩
  let V := d.primeFactors.erase q
  have he : modulus V * q = d :=
    (prod_erase_mul _ (fun q => q) hq1).trans
      (Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hdp))
  have ht1 : 1 ≤ modulus V := mod_pos (fun _ hq => Nat.prime_of_mem_primeFactors
    (mem_erase.mp hq).2)
  refine ⟨V,mem_powerset.mpr ?_,q,?_,he.symm ▸ hdp⟩
  · intro r hr
    obtain ⟨hr1,hr2,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hr).2
    exact in_later.mpr ⟨hr1,hb _ hr1 (dvd_trans hr2 hdp),
      (Nat.le_of_dvd hd1 hr2).trans hd2⟩
  rw [inside ht1 hR,he]
  exact ⟨hq,hb _ hq (dvd_trans hv hdp),h2,h1⟩

def fringe (Q R : ℕ) (U : Finset ℕ) := U.filter (fun p => ¬ separated Q R p)

def countAt (U : Finset ℕ) (t q : ℕ) : ℝ := (U.filter (fun p => t*q ∣ p)).card

lemma union_bound (hR : 1 ≤ R) (hu : R ≤ Q) (hg : ∀ p ∈ U, Twins.both n z p)
    (hs : ∀ p ∈ U, Squarefree p) :
    ((fringe Q R U).card:ℝ) ≤
      ∑ V ∈ (later z n).powerset, ∑ q ∈ options Q R (modulus V) z, countAt U (modulus V) q := by
  let A (V : Finset ℕ) (q : ℕ) := U.filter (fun p => modulus V*q ∣ p)
  have hh : fringe Q R U ⊆ (later z n).powerset.biUnion
      (fun V => (options Q R (modulus V) z).biUnion (A V)) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have ht := hg _ h1
    obtain ⟨V,hV,q,hq,hd⟩ := caught hR hu ht.1 ht.2.1.le (hs _ h1) ht.2.2.1 h2
    exact mem_biUnion.mpr ⟨V,hV,mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨h1,hd⟩⟩⟩
  have hv := (card_le_card hh).trans (card_biUnion_le.trans
    (sum_le_sum (fun _ _ => card_biUnion_le)))
  simpa only [Nat.cast_sum,countAt,A] using (Nat.cast_le.mpr hv : (_:ℝ) ≤ _)

#print axioms caught
#print axioms union_bound

end ZwsAudit.Strip
end
