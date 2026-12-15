import ZwsCheckPrimeMarkTaxed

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

lemma from_set (hs : Squarefree p) (hF : V ⊆ p.primeFactors) :
    modulus V ∣ p ∧ p / modulus V = modulus (p.primeFactors \ V) := by
  have h1 : 0 < modulus V :=
    mod_pos fun _ h => Nat.prime_of_mem_primeFactors (hF h)
  have h2 : modulus V * modulus (p.primeFactors \ V) = p := by
    rw [modulus,modulus,mul_comm,prod_sdiff hF,Nat.prod_primeFactors_of_squarefree hs]
  constructor
  · exact ⟨_,h2.symm⟩
  exact Nat.div_eq_of_eq_mul_right h1 h2.symm

lemma large_after (hs : Squarefree p) (hF : V ⊆ p.primeFactors)
    (hc : ∀ q ∈ p.primeFactors, q ≤ X → q ∈ V) :
    beyond X (p / modulus V) := by
  rw [(from_set hs hF).2]
  intro q hq hd
  obtain ⟨t,ht,ht'⟩ := (hq.prime.dvd_finsetProd_iff (S:=p.primeFactors \ V) (fun i => i)).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hq
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp ht).1)).mp ht'
  rw [he]
  exact lt_of_not_ge (fun hh => (mem_sdiff.mp ht).2 (hc _ (mem_sdiff.mp ht).1 hh))

lemma multiply_small (hp : 0 < X) (hx : ∀ q ∈ V, q ≤ X) (hs : V.card ≤ B) :
    modulus V ≤ X^B := by
  refine le_trans ?_ (Nat.pow_le_pow_right hp hs)
  rw [← prod_const]
  exact Finset.prod_le_prod hx

lemma find_large (hx : 0 < X) (ht : X^B ≤ D)
    (hs : Squarefree p) (hp : 0 < p) (hb : num p ≤ B)
    (hd : d ∣ p) (hu : D < d) : ∃ r ∈ d.primeFactors, X < r := by
  by_contra! h
  have hv := multiply_small hx h ((card_le_card (rad_sub hd hp)).trans hb)
  rw [modulus,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)] at hv
  exact hu.not_ge (hv.trans ht)

#print axioms from_set
#print axioms large_after
#print axioms multiply_small
#print axioms find_large

end ZwsAudit.PrimeMark
end
