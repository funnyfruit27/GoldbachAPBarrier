import ZwsCheckQuarterFactors
import ZwsCheckQuarterTwo

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma psi_pair (hl : 0 < log n) (hm : 0 < m) (ha : 0 ≤ α) (hh : α < β)
    (h : lights n m β = {q,t}) (hq : q.Prime) (ht : t.Prime) (he : q ≠ t) :
    psi n α β m = 1 - cut n α β q - cut n α β t + cut n α β (q*t) := by
  have hc := (Nat.coprime_primes hq ht).mpr he
  have h1 : product n m β = q*t := by rw [product,h,modulus,prod_pair he]
  rw [collapse hl hm hh,h1,Nat.divisors_mul,Finset.mul_def,sum_image hc.mul_injOn_divisors,hq.divisors,ht.divisors]
  simp only [sum_product,sum_pair (Ne.symm hq.ne_one),sum_pair (Ne.symm ht.ne_one),
      one_mul,mul_one,Zero.mob_mul hc,Zero.mobp hq,Zero.mobp ht,Zero.mob1,cut_one n ha hh]
  ring

lemma debt_one (hl : 0 < log n) (hm : room n m) (ha : 0 ≤ α) (hh : α < β)
    (h : Four n r m α β) :
    -1 ≤ psi n α β m := by
  obtain ⟨q,t,u,hq,ht,hne,_,_,_,_,_,he,_⟩ := h
  rw [psi_pair hl hm.2.2 ha hh he hq ht hne]
  linarith only [(cut_range n q hh).2,(cut_range n t hh).2,(cut_range n (q*t) hh).1]

lemma product_four (n : ℕ) (hr : r.Prime) (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (he : m = r*q*t*u) :
    coordinate n m = coordinate n r + coordinate n q + coordinate n t + coordinate n u := by
  rw [he,coord_mul n (Nat.mul_pos (Nat.mul_pos hr.pos hq.pos) ht.pos) hu.pos,
    coord_mul n (Nat.mul_pos hr.pos hq.pos) ht.pos,coord_mul n hr.pos hq.pos]

lemma four_cases (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (he : m = r*q*t*u) (hd : p ∣ m) : p=r ∨ p=q ∨ p=t ∨ p=u := by
  rw [he,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp hr,Nat.prime_dvd_prime_iff_eq hp hq,
    Nat.prime_dvd_prime_iff_eq hp ht,Nat.prime_dvd_prime_iff_eq hp hu] at hd
  tauto

lemma fresh_partner (hl : 0 < log n) (hm : room n m)
    (hr : r ∈ line n)
    (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (he : m = r*q*t*u) (hq1 : coordinate n q < right-coordinate n r)
    (ht1 : coordinate n t < right-coordinate n r)
    (hu1 : coordinate n r < coordinate n u) :
    lights n m (right-coordinate n u) = ∅ := by
  obtain ⟨hp,hx,_⟩ := x_line hl hr
  have h1 := product_four n hp hq ht hu he
  have h2 := hm.1
  have h3 : right-coordinate n u ≤ coordinate n r := by
    unfold right
    linarith only [hx,hu1]
  have hs := restricted hp hq ht hu he h3 (h3.trans hu1.le)
  refine eq_empty_of_forall_notMem fun p h => ?_
  have hv := (light_iff.mp h).2.2.2
  have hh := hs h
  rw [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl <;> linarith only [hv,h2,h1,hq1,ht1]

#print axioms psi_pair
#print axioms debt_one
#print axioms product_four
#print axioms fresh_partner

end ZwsAudit.Quarter
end
