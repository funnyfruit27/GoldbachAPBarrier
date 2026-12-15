import ZwsCheckPrimeMarkMulti
import ZwsCheckPrimeMarkTwo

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

lemma free_mul : freeOfLarge Y (r*s) ↔ freeOfLarge Y r ∧ freeOfLarge Y s := by
  constructor
  · exact fun h => ⟨fun q hq hd => h q hq (dvd_trans hd (dvd_mul_right ..)),
      fun q hq hd => h q hq (dvd_trans hd (dvd_mul_left ..))⟩
  exact fun h q hq hd => (hq.dvd_mul.mp hd).elim (h.1 q hq) (h.2 q hq)

lemma free_prime (hr : r.Prime) : freeOfLarge Y r ↔ r ≤ Y := by
  refine ⟨fun h => h _ hr (dvd_refl _),fun h q hq hd => ?_⟩
  rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp hd]
  exact h

lemma restrict_support (hp : 0 < p) (hf : Squarefree p) (hv : R ∣ p)
    (h : ∀ r ∈ marked Q p, r ∣ R)
    (f : ℕ → ℝ) (h0 : ∀ d ∈ p.divisors, f d ≠ 0 → d ≤ Q) :
    ∑ d ∈ p.divisors, f d = ∑ d ∈ R.divisors, f d := by
  symm
  refine sum_subset (fun _ hd => Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hv,hp.ne'⟩) ?_
  intro d hd hh
  by_contra hn
  have hx := h0 d hd hn
  have hg := Nat.dvd_of_mem_divisors hd
  have ht : modulus d.primeFactors ∣ R := by
    apply (mod_dvd (fun _ hr => Nat.prime_of_mem_primeFactors hr)).mpr
    intro r hr
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hr
    exact h r ((small_mem hp).mpr ⟨ha,dvd_trans hb hg,
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hb).trans hx⟩)
  rw [show modulus d.primeFactors = d from
    Nat.prod_primeFactors_of_squarefree (hf.squarefree_of_dvd hg)] at ht
  exact hh (Nat.mem_divisors.mpr ⟨ht,(Nat.pos_of_dvd_of_pos hv hp).ne'⟩)

lemma multi_subset (hp : 0 < p) (hf : Squarefree p) (hv : R ∣ p)
    (h : ∀ r ∈ marked Q p, r ∣ R) (hD : D ≤ Q) (Y : ℕ) :
    multi Y D p = multi Y D R := by
  refine restrict_support hp hf hv h _ ?_
  intro d _ hn
  by_contra! h1
  exact hn (by rw [ite_eq_right (hD.trans_lt h1).not_ge,mul_zero])

lemma multi_clean (hp : 0 < p) (hD : 1 ≤ D) (h : beyond Y p) :
    multi Y D p = 1 := by
  rw [multi,sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩),
    part_one,ite_eq_left hD,mul_one]
  intro d hd h1
  obtain ⟨r,hr,hh⟩ := Nat.exists_prime_and_dvd h1
  have hz : ¬ freeOfLarge Y d := fun he =>
    (h r hr (dvd_trans hh (Nat.dvd_of_mem_divisors hd))).not_ge (he r hr hh)
  rw [part,ite_eq_right hz,zero_mul]

lemma sorted_three (he : (marked Q p).card = 3) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ marked Q p = {r,s,t} := by
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := Finset.card_eq_three.mp he
  rw [heq]
  rcases lt_or_gt_of_ne hab with ha|ha
  · rcases lt_or_gt_of_ne hbc with hb|hb
    · exact ⟨a,b,c,ha,hb,rfl⟩
    rcases lt_or_gt_of_ne hac with hc|hc
    · exact ⟨a,c,b,hc,hb,by ext; simp only [mem_insert,mem_singleton];tauto⟩
    exact ⟨c,a,b,hc,ha,by ext; simp only [mem_insert,mem_singleton];tauto⟩
  rcases lt_or_gt_of_ne hac with hc|hc
  · exact ⟨b,a,c,ha,hc,by rw [insert_comm b a]⟩
  rcases lt_or_gt_of_ne hbc with hb|hb
  · exact ⟨b,c,a,hb,hc,by ext; simp only [mem_insert,mem_singleton];tauto⟩
  exact ⟨c,b,a,hb,ha,by ext; simp only [mem_insert,mem_singleton];tauto⟩

#print axioms free_mul
#print axioms free_prime
#print axioms restrict_support
#print axioms multi_subset
#print axioms multi_clean
#print axioms sorted_three

end ZwsAudit.PrimeMark
end
