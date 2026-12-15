import ZwsCheckQuarterFour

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

def endA (n r : ℕ) := left-coordinate n r
def endB (n r : ℕ) := right-coordinate n r
def response (n r m : ℕ) :=
  if r ∣ m then psi n (endA n r) (endB n r) m else 0
def Outside (n m : ℕ) : Prop := ∃ u : ℕ, u.Prime ∧ u ∣ m ∧
  499/1000 < coordinate n u ∧ coordinate n u < 1-left
def DebtTail (n m : ℕ) : Prop :=
  5 ≤ m.primeFactorsList.length ∨ (m.primeFactorsList.length = 4 ∧ Outside n m)
def relevant (n r m : ℕ) : Prop := r ∣ m ∧ bad n m (endA n r) (endB n r)

lemma ends (hl : 0 < log n) (hr : r ∈ line n) :
    Permitted n r (1/10000) (endA n r) (endB n r) := by
  obtain ⟨_,_,h,_⟩ := x_line hl hr
  unfold Permitted endA endB left right
  exact ⟨by linarith,by linarith,by linarith⟩

lemma ramp_bounds (hl : 0 < log n) (hr : r ∈ line n) :
    0 ≤ endA n r ∧ endA n r < endB n r ∧ coordinate n r + endB n r ≤ right := by
  obtain ⟨h1,h2,h3⟩ := ends hl hr
  exact ⟨by linarith,by linarith,h3⟩

lemma coprime_here (hp : p ∈ samples (n/2) (5*n/8)) (hm : 0 < n-p)
    (hu : u.Prime) (hd : u ∣ n-p) : n.Coprime u := by
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  rw [Nat.coprime_comm,hu.coprime_iff_not_dvd]
  intro he
  have hd' := Nat.dvd_sub he hd
  rw [Nat.sub_sub_self (by omega : p ≤ n)] at hd'
  have hu1 := (Nat.prime_dvd_prime_iff_eq hu hpr).mp hd'
  have hv := Nat.le_of_dvd hm hd
  omega

lemma inner_pair (hl : 0 < log n) (hr : r ∈ line n)
    (hp : p ∈ samples (n/2) (5*n/8)) (hm : room n (n-p))
    (hd : relevant n r (n-p)) (he : ¬DebtTail n (n-p)) :
    ∃ u ∈ line n, r ≠ u ∧ response n u (n-p) = 1 ∧ -1 ≤ response n r (n-p) ∧
      (∀ s ∈ line n, s ∣ n-p → s=r ∨ s=u) ∧
      (∀ s ∈ line n, p ∉ locations n s) := by
  obtain ⟨ha,hh,hb⟩ := ramp_bounds hl hr
  have ht := alternatives hl hr hb hm hd.1 hd.2
  obtain ⟨hfour,h4⟩ := ht.resolve_left (fun h => he (Or.inl h))
  have h5 := debt_one hl hm ha hh h4
  obtain ⟨q,t,u,hq,ht,_,hu,hq1,ht1,hu1,hprod,_,hqt⟩ := h4
  have hd' : u ∣ n-p := by rw [hprod];exact dvd_mul_left _ _
  have h0 := (x_line hl hr).1
  have hxu : coordinate n u < 1-left := by
    unfold endA at hqt
    linarith only [hqt,hm.2.1,product_four n h0 hq ht hu hprod]
  have hu' : u ∈ line n := Cap.in_factors.mpr ⟨hu,
    lt_of_not_ge (fun hv => ((x_line hl hr).2.1.trans hu1).not_ge
      ((coordinate_le hl hu.pos).mpr hv)),
    (coordinate_le hl hu.pos).mp (le_of_not_gt (fun hx =>
      he (Or.inr ⟨hfour,u,hu,hd',hx,hxu⟩))),coprime_here hp hm.2.2 hu hd'⟩
  obtain ⟨ha',hh',_⟩ := ramp_bounds hl hu'
  have h6 := psi_one hl hm.2.2 ha' hh' (fresh_partner hl hm hr hq ht hu hprod hq1 ht1 hu1)
  have h7 : r ≠ u := fun h => by rw [h] at hu1;exact lt_irrefl _ hu1
  refine ⟨u,hu',h7,?_,?_,?_,?_⟩
  · rw [response,ite_eq_left hd']
    exact h6
  · rwa [response,ite_eq_left hd.1]
  · intro s hs hds
    have hs' := x_line hl hs
    have hsmall := (disjoint_sizes hl hr hb).1
    rcases four_cases hs'.1 h0 hq ht hu hprod hds with h|h|h|h
    · exact Or.inl h
    · rw [h] at hs'
      linarith only [hs'.2.1,hq1,hsmall]
    · rw [h] at hs'
      linarith only [hs'.2.1,ht1,hsmall]
    exact Or.inr h
  intro s hs he'
  have heq := (mem_filter.mp (place_info he').2).2
  have hqd : q ∣ n-p := by rw [hprod];exact (dvd_mul_left q r).mul_right _ |>.mul_right _
  have hsq : s ≤ q := heq ▸ Nat.minFac_le_of_dvd hq.two_le hqd
  have hs' := x_line hl hs
  linarith only [hq1,(disjoint_sizes hl hr hb).1,hs'.2.1,coord_mono hl hs'.1.pos hsq]

#print axioms ends
#print axioms coprime_here
#print axioms inner_pair

end ZwsAudit.Quarter
end
