import ZwsCheckCubeMask

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter (lights product bad Four light_primes product_dvd product_pos includes product_four four_cases coprime_here ticket)
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma ramp_bounds (hl : 0 < log n) (hr : r ∈ line n) :
    0 ≤ endA n r ∧ endA n r + 4*gap = endB n r ∧ coordinate n r + endB n r ≤ upperEnd := by
  obtain ⟨ha,_,hb⟩ := Shell.ramp_bounds hl hr
  exact ⟨ha,by unfold endA endB lowerEnd upperEnd;ring,hb⟩

lemma psi_pair (hl : 0 < log n) (hm : 0 < m) (ha : 0 ≤ α) (hh : α + 4*gap = β)
    (h : lights n m β = {q,t}) (hq : q.Prime) (ht : t.Prime) (he : q ≠ t) :
    psi n α β m = 1 - cut n α β q - cut n α β t + cut n α β (q*t) := by
  have hc := (Nat.coprime_primes hq ht).mpr he
  have h1 : product n m β = q*t := by rw [product,h,modulus,prod_pair he]
  rw [collapse hl hm hh,h1,Nat.divisors_mul,Finset.mul_def,sum_image hc.mul_injOn_divisors,hq.divisors,ht.divisors]
  simp only [sum_product,sum_pair (Ne.symm hq.ne_one),sum_pair (Ne.symm ht.ne_one),
      one_mul,mul_one,Zero.mob_mul hc,Zero.mobp hq,Zero.mobp ht,Zero.mob1,cut_one n ha hh]
  ring

lemma debt_one (hl : 0 < log n) (hm : Quarter.room n m) (ha : 0 ≤ α) (hh : α + 4*gap = β)
    (h : Four n r m α β) :
    -1 ≤ psi n α β m := by
  obtain ⟨q,t,u,hq,ht,hne,_,_,_,_,_,he,_⟩ := h
  rw [psi_pair hl hm.2.2 ha hh he hq ht hne]
  linarith only [(cut_range n q hh).2,(cut_range n t hh).2,(cut_range n (q*t) hh).1]

theorem indicator (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ upperEnd) (ha : 0 ≤ α) (hh : α + 4*gap = β)
    (hm : 0 < n-p) :
    (if p ∈ locations n r then (1:ℝ) else 0) ≤
    (if r ∣ n-p then psi n α β (n-p) else 0) +
    (if r ∣ n-p ∧ bad n (n-p) α β then -psi n α β (n-p) else 0) := by
  by_cases h : p ∈ locations n r
  · have he := (mem_filter.mp (place_info h).2).2
    have hf := light_none hl hr hb he
    have h1 : r ∣ n-p := he ▸ Nat.minFac_dvd (n-p)
    have h2 : ¬bad n (n-p) α β := fun hx => by simpa [hf] using hx.1
    simp only [ite_eq_left h,ite_eq_left h1,h2,and_false,ite_false,add_zero,psi_one hl hm ha hh hf,le_refl]
  rw [ite_eq_right h]
  by_cases hd : r ∣ n-p
  swap
  · simp [hd]
  rw [ite_eq_left hd]
  split
  · rw [add_neg_cancel]
  rename_i h'
  rw [add_zero]
  exact le_of_not_gt fun hneg => h' ⟨hd,confined hl hm ha hh hneg⟩
#print axioms ramp_bounds
#print axioms psi_pair
#print axioms debt_one
#print axioms indicator

end ZwsAudit.Cube
end
