import ZwsCheckPrimeMarkBandFinal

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

def lives (Y K d : ℕ) := freeOfLarge Y d ∧ num d ≤ K
def validWords (z D Y K p : ℕ) :=
  (words z D).filter fun d => d ∣ p ∧ lives Y K d

lemma word_subset (hp : 0 < p) (hd : d ∈ validWords z D Y K p) :
    d.primeFactors ⊆ marked Y p := by
  obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hd
  intro r hr
  obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hr
  exact (small_mem hp).mpr ⟨ha,hb.trans h1,h2 _ ha hb⟩

lemma marked_mod (hp : 0 < p) (hU : U ⊆ marked Y p) : (modulus U).primeFactors = U :=
  Nat.primeFactors_prod fun _ h => ((small_mem hp).mp (hU h)).1

lemma subset_word (hs : Squarefree p) (hb : beyond z p) (hk : num p ≤ K)
    (hy : 1 ≤ Y) (hd : Y^K ≤ D) (hU : U ⊆ marked Y p) :
    modulus U ∈ validWords z D Y K p := by
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  have hm := marked_mod hp hU
  have hf : U ⊆ p.primeFactors := hU.trans (filter_subset ..)
  have h1 : 1 ≤ modulus U := mod_pos fun _ h => Nat.prime_of_mem_primeFactors (hf h)
  have h2 := (from_set hs hf).1
  have hc := (card_le_card hf).trans hk
  have hx : modulus U ≤ Y^U.card := by
    have ht : (∏ r ∈ U, r) ≤ ∏ _r ∈ U, Y :=
      prod_le_prod fun _ h => ((small_mem hp).mp (hU h)).2.2
    rwa [prod_const] at ht
  have hu := hx.trans ((Nat.pow_le_pow_right hy hc).trans hd)
  have ht : freeOfLarge Y (modulus U) := by
    intro r hr h
    have hv := Nat.mem_primeFactors.mpr ⟨hr,h,ne_of_gt h1⟩
    rw [hm] at hv
    exact ((small_mem hp).mp (hU hv)).2.2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hu⟩,hs.squarefree_of_dvd h2,
    fun _ hr h => hb _ hr (h.trans h2)⟩,h2,ht,?_⟩
  rwa [num,hm]

lemma valid_power (hs : Squarefree p) (hb : beyond z p) (hk : num p ≤ K)
    (hy : 1 ≤ Y) (hd : Y^K ≤ D) (f : Finset ℕ → ℝ) :
    ∑ d ∈ validWords z D Y K p, f d.primeFactors = ∑ U ∈ (marked Y p).powerset, f U := by
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  refine sum_bij' (fun d _ => d.primeFactors) (fun U _ => modulus U)
    (fun _ h => mem_powerset.mpr (word_subset hp h))
    (fun _ h => subset_word hs hb hk hy hd (mem_powerset.mp h)) ?_
    (fun _ h => marked_mod hp (mem_powerset.mp h)) (fun _ _ => rfl)
  intro d h
  exact Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (mem_filter.mp h).2.1)

#print axioms word_subset
#print axioms marked_mod
#print axioms subset_word
#print axioms valid_power

end ZwsAudit.PrimeMark
end
