import ZwsCheckPrimeMarkTags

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

lemma small_mem (hp : 0 < p) : r ∈ marked D p ↔ r.Prime ∧ r ∣ p ∧ r ≤ D := by
  simp only [marked,mem_filter,Nat.mem_primeFactors,and_assoc]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,hp.ne',h.2.2⟩⟩

lemma marked_mono (hD : D ≤ Q) (p : ℕ) : marked D p ⊆ marked Q p :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hD⟩

lemma complete_pair (hp : 0 < p) (hs : Squarefree p)
    (he : marked Q p = {r,s}) : ∀ d ∈ p.divisors, d ≤ Q → d ∣ r*s := by
  intro d hd hx
  have hv := Nat.dvd_of_mem_divisors hd
  have hf := hs.squarefree_of_dvd hv
  have hh : modulus d.primeFactors ∣ r*s := by
    apply (mod_dvd (fun _ hr => Nat.prime_of_mem_primeFactors hr)).mpr
    intro q hq
    obtain ⟨hw,ht,_⟩ := Nat.mem_primeFactors.mp hq
    have hh1 : q ∈ marked Q p := (small_mem hp).mpr
      ⟨hw,dvd_trans ht hv,(Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) ht).trans hx⟩
    rw [he,mem_insert,mem_singleton] at hh1
    rcases hh1 with rfl|rfl
    · exact dvd_mul_right .. 
    exact dvd_mul_left ..
  rw [show modulus d.primeFactors = d from Nat.prod_primeFactors_of_squarefree hf] at hh
  exact hh

lemma two_value (hp : 0 < p) (hf : Squarefree p)
    (he : marked Q p = {r,s}) (hne : r ≠ s) :
    plain Q p ≤ 0 := by
  obtain ⟨hr,hrd,hrQ⟩ := (small_mem hp).mp (show r ∈ marked Q p by simp [he])
  obtain ⟨hs,hsd,hsQ⟩ := (small_mem hp).mp (show s ∈ marked Q p by simp [he])
  have hc := (Nat.coprime_primes hr hs).mpr hne
  have hv := hc.mul_dvd_of_dvd_of_dvd hrd hsd
  have hu := Nat.mul_pos hr.pos hs.pos
  have hsub : (r*s).divisors ⊆ p.divisors := fun _ hd =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hv,hp.ne'⟩
  unfold plain
  rw [← sum_subset hsub (by
      intro d hd hn
      have h : ¬d ≤ Q := fun ht => hn (Nat.mem_divisors.mpr
        ⟨complete_pair hp hf he d hd ht,hu.ne'⟩)
      rw [ite_eq_right h,mul_zero])]
  rw [sum_coprime_divisors hc,hr.divisors,hs.divisors,sum_pair hr.one_lt.ne,
    sum_pair hs.one_lt.ne,sum_pair hs.one_lt.ne]
  have h1 := hr.one_lt.le.trans hrQ
  have h2 := hr.pos
  have h3 := hs.pos
  have h4 := log_order (Nat.le_of_dvd hp hv)
  change log (r*s:ℕ) ≤ log p at h4
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h4
  simp only [one_mul,mul_one,ite_eq_left h1,ite_eq_left hrQ,ite_eq_left hsQ,
    Zero.mob_mul hc,Zero.mobp hr,Zero.mobp hs,show mob 1 = 1 by simp [mob],
    Nat.cast_one,log_one,Nat.cast_mul,log_mul (by positivity : (r:ℝ) ≠ 0)
      (by positivity : (s:ℝ) ≠ 0)]
  split <;> linarith only [h4]

lemma three_small (hp : 0 < p) (hf : Squarefree p)
    (hm : 2 ≤ (marked Q p).card) (hh : 0 < plain Q p) : 3 ≤ (marked Q p).card := by
  by_contra! h
  obtain ⟨r,s,hne,he⟩ := Finset.card_eq_two.mp (show (marked Q p).card = 2 by omega)
  exact hh.not_ge (two_value hp hf he hne)

#print axioms small_mem
#print axioms marked_mono
#print axioms complete_pair
#print axioms two_value
#print axioms three_small

end ZwsAudit.PrimeMark
end
