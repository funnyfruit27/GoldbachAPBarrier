import ZwsCheckShellUniform

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma light_none (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ upperEnd) (hm : m.minFac = r) :
    lights n m β = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨hp,he,_,h⟩ := light_iff.mp hq
  have h1 : r ≤ q := hm ▸ Nat.minFac_le_of_dvd hp.two_le he
  have h2 := x_line hl hr
  have h3 := coord_mono hl h2.1.pos h1
  unfold upperEnd gap at hb
  linarith only [h,hb,h3,h2.2.1]

theorem indicator (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ upperEnd) (ha : 0 ≤ α) (hh : α < β)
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


def room (n m : ℕ) := 2*upperEnd < coordinate n m ∧ coordinate n m ≤ 1 ∧ 0 < m

lemma wide :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ samples (n/2) (5*n/8), room n (n-p) := by
  filter_upwards [Cap.powers_enough (by norm_num [upperEnd,gap] : 0 < 1-2*upperEnd) 4,
    logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 8] with n ht hl hn p hp
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hm : 1 ≤ n-p := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h1 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^(2*upperEnd))
  rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one] at h1
  have h2 : (n:ℝ) < 4*((n-p:ℕ):ℝ) := by exact_mod_cast (show n < 4*(n-p) by omega)
  refine ⟨lt_of_not_ge fun h => ?_,(coordinate_le hl hm).mpr ?_,hm⟩
  · linarith only [h1,h2,(coordinate_le hl hm).mp h]
  rw [Real.rpow_one]
  exact_mod_cast Nat.sub_le n p

lemma disjoint_sizes (hl : 0 < log n) (hr : r ∈ line n) (hb : coordinate n r + β ≤ upperEnd) :
    β < 1/4 ∧ β < coordinate n r := by
  unfold upperEnd gap at hb
  constructor <;> linarith only [hb,(x_line hl hr).2.1]

lemma tetra (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ upperEnd) (hm : room n m) (hd : r ∣ m)
    (ha : bad n m α β) :
    ∃ q t u : ℕ, q.Prime ∧ t.Prime ∧ q ≠ t ∧ 0 < u ∧
      coordinate n q < β ∧ coordinate n t < β ∧
      coordinate n r < coordinate n u ∧ m = r*q*t*u := by
  obtain ⟨q,hq,t,ht,he⟩ := one_lt_card.mp ha.1
  obtain ⟨hp,hqd,_,hq1⟩ := light_iff.mp hq
  obtain ⟨hp',htd,_,ht1⟩ := light_iff.mp ht
  have h := disjoint_sizes hl hr hb
  have hr1 := (x_line hl hr).1
  have hq2 : r ≠ q := by rintro rfl;linarith only [hq1,h.2]
  have ht2 : r ≠ t := by rintro rfl;linarith only [ht1,h.2]
  have hu := ((Nat.coprime_primes hr1 hp).mpr hq2).mul_dvd_of_dvd_of_dvd hd hqd
  have hv : (r*q).Coprime t := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hr1 hp').mpr ht2,(Nat.coprime_primes hp hp').mpr he⟩
  obtain ⟨u,hu⟩ := hv.mul_dvd_of_dvd_of_dvd hu htd
  have h0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hm.2.2 : 0 < r*q*t*u)
  refine ⟨q,t,u,hp,hp',he,h0,hq1,ht1,?_,hu⟩
  have hh := hm.1
  rw [hu,coord_mul n (Nat.mul_pos (Nat.mul_pos hr1.pos hp.pos) hp'.pos) h0,
    coord_mul n (Nat.mul_pos hr1.pos hp.pos) hp'.pos,coord_mul n hr1.pos hp.pos] at hh
  linarith only [hh,hb,hq1,ht1]

#print axioms wide
#print axioms tetra

theorem alternatives (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ upperEnd) (hm : room n m) (hd : r ∣ m)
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


lemma fresh_partner (hl : 0 < log n) (hm : room n m)
    (hr : r ∈ line n)
    (hq : q.Prime) (ht : t.Prime) (hu : u.Prime)
    (he : m = r*q*t*u) (hq1 : coordinate n q < upperEnd-coordinate n r)
    (ht1 : coordinate n t < upperEnd-coordinate n r)
    (hu1 : coordinate n r < coordinate n u) :
    lights n m (upperEnd-coordinate n u) = ∅ := by
  obtain ⟨hp,hx,_⟩ := x_line hl hr
  have h1 := product_four n hp hq ht hu he
  have h2 := hm.1
  have h3 : upperEnd-coordinate n u ≤ coordinate n r := by
    unfold upperEnd gap
    linarith only [hx,hu1]
  have hs := restricted hp hq ht hu he h3 (h3.trans hu1.le)
  refine eq_empty_of_forall_notMem fun p h => ?_
  have hv := (light_iff.mp h).2.2.2
  have hh := hs h
  rw [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl <;> linarith only [hv,h2,h1,hq1,ht1]


#print axioms indicator
#print axioms alternatives
#print axioms fresh_partner

end ZwsAudit.Shell
end
