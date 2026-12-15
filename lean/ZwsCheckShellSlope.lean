import ZwsCheckShellRim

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

lemma slope (hl : 0 < log n) (hq : q.Prime) (ht : t.Prime) (hh : α < β) :
    Quarter.cut n α β t - Quarter.cut n α β (q*t) ≤ coordinate n q / (β-α) := by
  have hq0 : 0 ≤ coordinate n q := div_nonneg (Real.log_natCast_nonneg q) hl.le
  rw [Quarter.cut,Quarter.cut,← sub_div,div_le_div_iff_of_pos_right (sub_pos.mpr hh),
      coord_mul n hq.pos ht.pos]
  simp only [ramp,max_def]
  split_ifs <;> linarith

lemma discounted (hl : 0 < log n) (hr : r ∈ line n) (hm : 0 < m)
    (hq : q.Prime) (ht : t.Prime) (hne : q ≠ t)
    (he : lights n m (endB n r) = {q,t}) :
    -psi n (endA n r) (endB n r) m ≤ penalty n q := by
  obtain ⟨ha,hh,_⟩ := ramp_bounds hl hr
  rw [psi_pair hl hm ha hh he hq ht hne,penalty]
  have h1 := (cut_range n q hh).2
  refine le_min ?_ ?_
  · linarith only [h1,(cut_range n t hh).2,(cut_range n (q*t) hh).1]
  have h2 := slope hl hq ht hh
  have h3 : gap ≤ endB n r - endA n r := (ends hl hr).2.1
  have h4 := div_le_div_of_nonneg_left
    (show 0 ≤ coordinate n q from div_nonneg (Real.log_natCast_nonneg q) hl.le) gap_pos h3
  linarith only [h1,h2,h4]

lemma is_charged (hl : 0 < log n) (hr : r ∈ line n) (hm : room n (n-p))
    (hp : p ∈ samples (n/2) (5*n/8))
    (hq : q.Prime) (ht : t.Prime) (hne : q ≠ t)
    (hu : u ∈ strip n) (hh : gap < coordinate n t)
    (hq1 : coordinate n q < 1/4) (ht1 : coordinate n t < 1/4)
    (he : n-p=r*q*t*u) (hs : lights n (n-p) (endB n r) = {q,t}) :
    log n * logWeight p * (-psi n (endA n r) (endB n r) (n-p)) ≤ charge n p := by
  have hq2 : q ∣ n-p := by rw [he];exact (dvd_mul_left q r).mul_right _ |>.mul_right _
  have ht2 : t ∣ n-p := by rw [he];exact (dvd_mul_left t (r*q)).mul_right _
  have hq3 : q ∈ small n := Cap.in_factors.mpr ⟨hq,
    by rw [Real.rpow_zero];exact_mod_cast hq.one_lt,
    (coordinate_le hl hq.pos).mp hq1.le,coprime_here hp hm.2.2 hq hq2⟩
  have ht3 : t ∈ medium n := Cap.in_factors.mpr ⟨ht,
    lt_of_not_ge fun hx => hh.not_ge ((coordinate_le hl ht.pos).mpr hx),
    (coordinate_le hl ht.pos).mp ht1.le,coprime_here hp hm.2.2 ht ht2⟩
  have hr0 := Cap.in_factors.mp hr
  have hpair : p ∈ paired n (u*q*t) := mem_filter.mpr ⟨hp,r,hr0.1,
    (Nat.floor_lt (by positivity)).mpr hr0.2.1,by rw [he];ring⟩
  have h1 : logWeight p ≤ log n := Real.log_le_log
    (by exact_mod_cast (mem_filter.mp hp).2.pos)
    (by exact_mod_cast (by have := hm.2.2;omega : p ≤ n))
  have h2 := mul_le_mul_of_nonneg_left h1 hl.le
  have h3 := mul_le_mul_of_nonneg_left (discounted hl hr hm.2.2 hq ht hne hs)
    (mul_nonneg hl.le (Real.log_natCast_nonneg p))
  rw [← sq] at h2
  exact (h3.trans (mul_le_mul_of_nonneg_right h2 (penalty_nn n q))).trans (charge_at hu ht3 hq3 hpair)

#print axioms slope
#print axioms discounted
#print axioms is_charged

end ZwsAudit.Shell
end
