import ZwsCheckPrimeMarkRate

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

def tags (z D : ℕ) := later z D ×ˢ ({1}:Finset ℕ)
def marked (D p : ℕ) := p.primeFactors.filter fun r => r ≤ D
def adjust (D p : ℕ) := 1 - ((marked D p).card : ℝ)
def balance (n D p : ℕ) := adjust D p * modelValue n p
def adjustedSum (n i j a b D : ℕ) :=
  ∑ p ∈ kept n i j a b, balance n D p

lemma allowed_tags (h : D*(cut n k)^4 ≤ standard n) :
    Allowed n i k (tags (cut n i) D) := by
  have hu : later (cut n i) D ⊆ Icc 1 D := by
    intro p hp
    obtain ⟨h1,_,h2⟩ := in_later.mp hp
    exact mem_Icc.mpr ⟨h1.one_lt.le,h2⟩
  constructor
  · have hd := card_le_card hu
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hd
    rw [tags,card_product,card_singleton,mul_one]
    exact (Nat.mul_le_mul_right _ hd).trans h
  · rintro ⟨p,q⟩ hv
    obtain ⟨hp,hq⟩ := mem_product.mp hv
    obtain rfl := mem_singleton.mp hq
    obtain ⟨hr,hs,_⟩ := in_later.mp hp
    refine ⟨hr.squarefree,squarefree_one,?_,fun _ hh ht => (hh.not_dvd_one ht).elim,?_⟩
    · intro r h1 h2
      rcases (Nat.dvd_prime hr).mp h2 with ha|ha
      · exact (h1.ne_one ha).elim
      exact ha.symm ▸ hs
    simpa using hr.one_lt
  rintro ⟨p,q⟩ hv
  obtain ⟨hp,hq⟩ := mem_product.mp hv
  obtain rfl := mem_singleton.mp hq
  rw [mul_one]
  exact (Nat.mul_le_mul_right _ (in_later.mp hp).2.2).trans h

lemma mark_count (hp : 0 < p) (hz : beyond z p) (n D : ℕ) :
    testAt (tags z D) (fun _ => 1) n p = (marked D p).card := by
  have hh : (later z D).filter (fun r => r ∣ p) = marked D p := by
    ext r
    simp only [marked,mem_filter,in_later,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨h.1.1,h.2,hp.ne'⟩,h.1.2.2⟩,
      fun h => ⟨⟨h.1.1,hz r h.1.1 h.1.2.1,h.2⟩,h.1.2.1⟩⟩
  rw [testAt,tags,Finset.sum_product]
  simp only [sum_singleton,one_mul,Sweep.flag,divides,one_dvd,ite_true,mul_one,← sum_filter,
    hh,sum_const,nsmul_eq_mul]

theorem transfer (hd : distribution n i j k a b ε) (h : D*(cut n k)^4 ≤ standard n) :
    |tally n i j a b - adjustedSum n i j a b D| ≤ ε * capacityAt n := by
  have hx := hd _ (fun _ => 1) (allowed_tags h) (by intro v _;simp)
  apply le_trans (le_of_eq ?_) hx
  rw [tally,adjustedSum,testSum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hz := both_here (mem_filter.mp hp).1
  rw [mark_count hz.1 hz.2.2.1,balance,adjust]
  ring

#print axioms allowed_tags
#print axioms mark_count
#print axioms transfer

end ZwsAudit.PrimeMark
end
