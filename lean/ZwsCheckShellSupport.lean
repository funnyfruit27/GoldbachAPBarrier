import ZwsCheckShellNet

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

lemma large_disjoint (hb : β < 1/4) : Disjoint (lights n m β) (heavy n m) :=
  disjoint_left.mpr fun _ hp hq =>
    (light_iff.mp hp).2.2.2.not_ge (hb.trans (heavy_iff.mp hq).2.2.2).le

lemma budget_products (hl : 0 < log n) (hm : room n m) (hb : β < 1/4) :
    coordinate n (product n m β) + (∑ q ∈ heavy n m, coordinate n q) ≤ 1 := by
  let U := lights n m β ∪ heavy n m
  have hu : U ⊆ m.primeFactors :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hp : ∀ q ∈ U, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp (hu h)).1
  have hd : modulus U ∣ m :=
    (mod_dvd hp).mpr (fun q h => (Nat.mem_primeFactors.mp (hu h)).2.1)
  have h1 := (coord_mono hl (mod_pos hp) (Nat.le_of_dvd hm.2.2 hd)).trans hm.2.1
  rw [Screened.log_prod n hp,show U=lights n m β ∪ heavy n m from rfl,
    sum_union (large_disjoint hb)] at h1
  rwa [log_product]

lemma rest_sum (hl : 0 < log n) (hr : r ∈ line n) (hm : room n m)
    (ht : relevant n r m) :
    r ∈ heavy n m ∧ (∑ q ∈ (heavy n m).erase r, coordinate n q) < 1-lowerEnd := by
  obtain ⟨hp,hx,_,_⟩ := x_line hl hr
  have h : r ∈ heavy n m := heavy_iff.mpr ⟨hp,ht.1,hm.2.2.ne',hx⟩
  have h1 := budget_products hl hm (disjoint_sizes hl hr (ramp_bounds hl hr).2.2).1
  rw [← add_sum_erase _ (coordinate n) h] at h1
  have h2 := ht.2.2
  unfold endA at h2
  exact ⟨h,by linarith only [h1,h2]⟩

lemma thin_support (hl : 0 < log n) (hr : r ∈ line n) (hm : room n m)
    (ht : relevant n r m) :
    1 ≤ (heavy n m).card ∧ (heavy n m).card ≤ 3 ∧
    (∀ q ∈ m.primeFactors, coordinate n q < 1-lowerEnd) ∧
    ((heavy n m).card = 3 → ∀ q ∈ (heavy n m).erase r, coordinate n q < 1/4 + 5*gap) := by
  obtain ⟨hx,hs⟩ := rest_sum hl hr hm ht
  have h1 := sum_le_sum (s:=(heavy n m).erase r) fun q hq =>
    (heavy_iff.mp (mem_of_mem_erase hq)).2.2.2.le
  rw [sum_const,nsmul_eq_mul] at h1
  have h2 : ((heavy n m).erase r).card ≤ 2 := by
    by_contra! he
    have h3 : (3:ℝ) ≤ ((heavy n m).erase r).card := by exact_mod_cast he
    unfold lowerEnd gap at hs
    linarith only [h3,h1,hs]
  have h4 := card_erase_add_one hx
  refine ⟨by omega,by omega,?_,?_⟩
  · intro q hq
    by_cases hh : 1/4 < coordinate n q
    swap
    · unfold lowerEnd gap;linarith
    by_cases he : q=r
    · subst q
      exact (x_line hl hr).2.2.1.trans_lt (by norm_num [edge,lowerEnd,gap])
    have hi : q ∈ (heavy n m).erase r := mem_erase.mpr ⟨he,mem_filter.mpr ⟨hq,hh⟩⟩
    refine lt_of_le_of_lt (single_le_sum ?_ hi) hs
    exact fun _ h => le_trans (by norm_num) (heavy_iff.mp (mem_of_mem_erase h)).2.2.2.le
  intro hq q he
  have hc : (((heavy n m).erase r).erase q).card = 1 := by
    have := card_erase_add_one he
    omega
  have h3 := sum_le_sum (s:=((heavy n m).erase r).erase q) fun j hj =>
    (heavy_iff.mp (mem_of_mem_erase (mem_of_mem_erase hj))).2.2.2.le
  rw [sum_const,hc,one_smul] at h3
  rw [← add_sum_erase _ _ he] at hs
  unfold lowerEnd at hs
  linarith only [hs,h3]

#print axioms rest_sum
#print axioms thin_support

end ZwsAudit.Shell
end
