import ZwsCheckCrownRadius

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

def smoothAt (y M : ℕ) := ∀ q : ℕ, q.Prime → q ∣ M → q ≤ y

def screen (y : ℕ) := modulus (Cap.primesTo y)

theorem screen_bound (y : ℕ) : smoothAt y (screen y) := by
  intro q hq hd
  have hx := Nat.mem_primeFactors.mpr ⟨hq,hd,(mod_pos (prime_at y)).ne'⟩
  rw [screen,modulus,Nat.primeFactors_prod (prime_at y)] at hx
  exact (mem_Icc.mp (mem_filter.mp hx).1).2

theorem screen_pass (h : p.Coprime (screen y)) : beyond y p := by
  intro q hq hd
  by_contra! hu
  have hm : q ∈ Cap.primesTo y :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,hu⟩,hq⟩
  have hh : q ∣ screen y := dvd_prod_of_mem (fun r => r) hm
  have h1 := Nat.dvd_gcd hd hh
  rw [h.gcd_eq_one] at h1
  exact hq.ne_one (Nat.eq_one_of_dvd_one h1)

lemma detected (hy : 1 ≤ border n i) (hm : smoothAt (border n i) M)
    (hp : node n i p) (hd : d ∣ p) (he : d ∣ M) : d ≤ radius n i := by
  have hs := hp.2.2.2.1.squarefree_of_dvd hd
  have hx : d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hs).symm
  have h1 : d.primeFactors.card ≤ depthAt i :=
    (card_le_card (rad_sub hd hp.1)).trans hp.2.2.2.2
  calc
    d = ∏ q ∈ d.primeFactors, q := hx
    _ ≤ ∏ _ ∈ d.primeFactors, border n i := by
      refine Finset.prod_le_prod fun q hq => ?_
      obtain ⟨hqr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      exact hm q hqr (dvd_trans hqd he)
    _ ≤ radius n i := by rw [prod_const];exact Nat.pow_le_pow_right hy h1

#print axioms screen_bound
#print axioms screen_pass
#print axioms detected

end ZwsAudit.Crown
end
