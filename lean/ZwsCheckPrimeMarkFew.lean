import ZwsCheckPrimeMarkJump
import ZwsCheckPrimeMarkSupport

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

lemma through_marks (hp : 0 < p) (hf : Squarefree p) (hv : R ∣ p)
    (h : ∀ r ∈ marked Y p, r ∣ R) (D : ℕ) :
    multi Y D p = multi Y D R := by
  symm
  refine sum_subset (fun _ hd => Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hv,hp.ne'⟩) ?_
  intro d hd hh
  by_cases hs : freeOfLarge Y d
  · have hg := Nat.dvd_of_mem_divisors hd
    have ht : modulus d.primeFactors ∣ R := by
      apply (mod_dvd (fun _ hr => Nat.prime_of_mem_primeFactors hr)).mpr
      intro r hr
      obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hr
      exact h r ((small_mem hp).mpr ⟨ha,dvd_trans hb hg,hs r ha hb⟩)
    rw [show modulus d.primeFactors = d from
      Nat.prod_primeFactors_of_squarefree (hf.squarefree_of_dvd hg)] at ht
    exact (hh (Nat.mem_divisors.mpr ⟨ht,(Nat.pos_of_dvd_of_pos hv hp).ne'⟩)).elim
  rw [part,ite_eq_right hs,zero_mul]

lemma single_zero (hp : 0 < p) (hf : Squarefree p) (hD : Y ≤ D)
    (he : (marked Y p).card = 1) : multi Y D p = 0 := by
  obtain ⟨r,ha⟩ := card_eq_one.mp he
  obtain ⟨hr,hd,hy⟩ := (small_mem hp).mp (show r ∈ marked Y p by rw [ha];simp)
  have ht (q : ℕ) (hq : q ∈ marked Y p) : q ∣ r := by
    rw [ha,mem_singleton] at hq
    rw [hq]
  have hu := hy.trans hD
  have hx := hr.one_lt.le.trans hu
  rw [through_marks hp hf hd ht,multi,hr.divisors,sum_pair hr.one_lt.ne,part_one,
    part,ite_eq_left ((free_prime hr).mpr hy),Zero.mobp hr,ite_eq_left hu,
    ite_eq_left hx]
  norm_num

lemma two_nonpos (hp : 0 < p) (hf : Squarefree p) (hD : Y ≤ D)
    (he : (marked Y p).card = 2) : multi Y D p ≤ 0 := by
  obtain ⟨r,s,hne,ha⟩ := Finset.card_eq_two.mp he
  obtain ⟨hr,hd,hy⟩ := (small_mem hp).mp (show r ∈ marked Y p by simp [ha])
  obtain ⟨hs,he',hx⟩ := (small_mem hp).mp (show s ∈ marked Y p by simp [ha])
  have ht (q : ℕ) (hq : q ∈ marked Y p) : q ∣ r*s := by
    rw [ha,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact dvd_mul_right ..
    exact dvd_mul_left ..
  have hc := (Nat.coprime_primes hr hs).mpr hne
  have hh := hc.mul_dvd_of_dvd_of_dvd hd he'
  have hu := hy.trans hD
  have hv := hx.trans hD
  have h1 := hr.one_lt.le.trans hu
  rw [through_marks hp hf hh ht,multi,sum_coprime_divisors hc,hr.divisors,hs.divisors,
    sum_pair hr.one_lt.ne,sum_pair hs.one_lt.ne,sum_pair hs.one_lt.ne]
  have h2 := (free_prime hr).mpr hy
  have h3 := (free_prime hs).mpr hx
  have h4 := free_mul.mpr ⟨h2,h3⟩
  simp only [one_mul,mul_one,part_one,ite_eq_left h1,ite_eq_left hu,ite_eq_left hv]
  rw [part,ite_eq_left h3,part,ite_eq_left h2,part,ite_eq_left h4,Zero.mob_mul hc,
    Zero.mobp hr,Zero.mobp hs]
  split <;> norm_num

lemma small_positive (hp : 0 < p) (hf : Squarefree p) (hD : Y ≤ D)
    (hy : Y ≤ Q) (hc : ¬ beyond Y p) (he : (marked Q p).card ≤ 2) :
    0 ≤ multi Y D p * plain Q p := by
  have hu := card_le_card (marked_mono hy p)
  have hv := mt (empty_count hp).mp hc
  rcases eq_or_ne (marked Y p).card 1 with h|h
  · rw [single_zero hp hf hD h,zero_mul]
  have ht := two_nonpos hp hf hD (by omega : (marked Y p).card = 2)
  have hh : plain Q p ≤ 0 := le_of_not_gt fun hx =>
    (show ¬3 ≤ (marked Q p).card by omega) (three_small hp hf (by omega) hx)
  exact mul_nonneg_of_nonpos_of_nonpos ht hh

#print axioms through_marks
#print axioms single_zero
#print axioms two_nonpos
#print axioms small_positive

end ZwsAudit.PrimeMark
end
