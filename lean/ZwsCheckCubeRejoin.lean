import ZwsCheckCubeCases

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

def response (n r m : ℕ) :=
  if r ∣ m then psi n (endA n r) (endB n r) m else 0

lemma inner_pair (hl : 0 < log n) (hr : r ∈ line n)
    (hp : p ∈ samples (n/2) (5*n/8)) (hm : room n (n-p))
    (hd : relevant n r (n-p)) (he : ¬DebtTail n (n-p)) :
    ∃ u ∈ line n, r ≠ u ∧ response n u (n-p) = 1 ∧ -1 ≤ response n r (n-p) ∧
      (∀ s ∈ line n, s ∣ n-p → s=r ∨ s=u) ∧
      (∀ s ∈ line n, p ∉ locations n s) := by
  obtain ⟨ha,hh,hb⟩ := ramp_bounds hl hr
  have ht := alternatives hl hr hb hm hd.1 hd.2
  obtain ⟨hfour,h4⟩ := ht.resolve_left (fun h => he (Or.inl h))
  have h0' : Quarter.room n (n-p) := by
    refine ⟨lt_trans ?_ hm.1,hm.2⟩
    norm_num [right,upperEnd,gap]
  have h5 := debt_one hl h0' ha hh h4
  obtain ⟨q,t,u,hq,ht,_,hu,hq1,ht1,hu1,hprod,_,hqt⟩ := h4
  have hd' : u ∣ n-p := by rw [hprod];exact dvd_mul_left _ _
  have h0 := (x_line hl hr).1
  have hxu : coordinate n u < 1-lowerEnd := by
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


#print axioms inner_pair

def outstanding (n r m : ℕ) :=
  if relevant n r m ∧ DebtTail n m then -psi n (endA n r) (endB n r) m else 0

theorem together (hl : 0 < log n) (hp : p ∈ samples (n/2) (5*n/8)) (hm : room n (n-p)) :
    (∑ r ∈ line n, ticket n r p) ≤
      ∑ r ∈ line n, (response n r (n-p) + outstanding n r (n-p)) := by
  by_cases h : ∃ r ∈ line n, relevant n r (n-p) ∧ ¬DebtTail n (n-p)
  · obtain ⟨r,hr,hx,ht⟩ := h
    obtain ⟨u,hu,hn,hi,hj,hcover,hmiss⟩ := inner_pair hl hr hp hm hx ht
    have h0 : (∑ r ∈ line n, ticket n r p) = 0 :=
      sum_eq_zero fun r hr => ite_eq_right (hmiss r hr)
    have hv : ({r,u} : Finset ℕ) ⊆ line n := insert_subset hr (singleton_subset_iff.mpr hu)
    rw [h0,← sum_sdiff hv,sum_pair hn]
    have hz : (∑ s ∈ line n \ ({r,u}:Finset ℕ),
        (response n s (n-p) + outstanding n s (n-p))) = 0 := by
      refine sum_eq_zero fun s hs => ?_
      obtain ⟨hs,he⟩ := mem_sdiff.mp hs
      rw [mem_insert,mem_singleton] at he
      have hsd : ¬s ∣ n-p := fun hd => he (hcover s hs hd)
      simp [response,outstanding,ht,hsd]
    rw [hz,hi]
    simp only [outstanding,ht,and_false,ite_false,add_zero,zero_add]
    linarith
  refine sum_le_sum fun r hr => ?_
  obtain ⟨ha,hh,hb⟩ := ramp_bounds hl hr
  have hi := indicator hl hr hb ha hh hm.2.2
  have hiff : relevant n r (n-p) ∧ DebtTail n (n-p) ↔ relevant n r (n-p) :=
    ⟨And.left,fun he => ⟨he,Classical.byContradiction fun hh => h ⟨r,hr,he,hh⟩⟩⟩
  simp only [outstanding,hiff]
  by_cases hc : r ∣ n-p ∧ bad n (n-p) (endA n r) (endB n r) <;>
    simpa only [ticket,response,relevant,hc,ite_true,ite_false] using hi

#print axioms together

end ZwsAudit.Cube
end
