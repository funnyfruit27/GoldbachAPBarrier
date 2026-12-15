import ZwsCheckQuarterShape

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

lemma four_factors (hr : r.Prime) (hq : q.Prime) (ht : t.Prime) (hu : 0 < u)
    (he : m = r*q*t*u) :
    m.primeFactorsList.length = 3 + ArithmeticFunction.cardFactors u := by
  rw [he,← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_mul (mul_ne_zero (mul_ne_zero hr.ne_zero hq.ne_zero)
      ht.ne_zero) hu.ne',
    ArithmeticFunction.cardFactors_mul (mul_ne_zero hr.ne_zero hq.ne_zero) ht.ne_zero,
    ArithmeticFunction.cardFactors_mul hr.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hr,ArithmeticFunction.cardFactors_apply_prime hq,
    ArithmeticFunction.cardFactors_apply_prime ht]

lemma restricted (hr : r.Prime) (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (he : m = r*q*t*u)
    (h1 : β ≤ coordinate n r) (h2 : β ≤ coordinate n u) :
    lights n m β ⊆ ({q,t} : Finset ℕ) := by
  intro s hs
  obtain ⟨hp,hd,_,hl⟩ := light_iff.mp hs
  rw [he,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hd
  rw [mem_insert,mem_singleton]
  rcases hd with ((h|h)|h)|h
  · exact (hl.not_ge ((Nat.prime_dvd_prime_iff_eq hp hr).mp h ▸ h1)).elim
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp ht).mp h)
  · exact (hl.not_ge ((Nat.prime_dvd_prime_iff_eq hp hu).mp h ▸ h2)).elim

theorem alternatives (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ right) (hm : room n m) (hd : r ∣ m)
    (ha : bad n m α β) :
    5 ≤ m.primeFactorsList.length ∨
      (m.primeFactorsList.length = 4 ∧ Four n r m α β) := by
  obtain ⟨q,t,u,hq,ht,hne,h0,hq1,ht1,hu1,he⟩ := tetra hl hr hb hm hd ha
  obtain ⟨hp,_,_⟩ := x_line hl hr
  have hl1 := four_factors hp hq ht h0 he
  have hu : 1 < u := by
    by_contra! hh
    have h := coord_mono hl h0 (show u ≤ r from hh.trans hp.pos)
    exact hu1.not_ge h
  have hv := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hu
  rcases le_or_gt 5 m.primeFactorsList.length with h|h
  · exact Or.inl h
  have hpu := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
    (show ArithmeticFunction.cardFactors u = 1 by omega)
  have hb' := (disjoint_sizes hl hr hb).2
  have hs := restricted hp hq ht hpu he hb'.le (hb'.trans hu1).le
  have ht' : lights n m β = {q,t} :=
    eq_of_subset_of_card_le hs (by rw [card_pair hne];exact ha.1)
  have hx' := ha.2
  rw [log_product,ht',sum_pair hne] at hx'
  exact Or.inr ⟨by omega,q,t,u,hq,ht,hne,hpu,hq1,ht1,hu1,he,ht',hx'⟩

lemma support (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ right) (hm : room n m) (hd : r ∣ m)
    (ha : bad n m α β) : 4 ≤ m.primeFactorsList.length := by
  rcases alternatives hl hr hb hm hd ha with h|h
  · omega
  exact h.1.ge

#print axioms four_factors
#print axioms restricted
#print axioms alternatives
#print axioms support

end ZwsAudit.Quarter
end
