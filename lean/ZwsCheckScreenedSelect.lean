import ZwsCheckScreenedBuckets

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def invoice (n r : ℕ) :=
  localMass n r * allow n (coordinate n r) +
  ∑ q ∈ ambient n, pairWeight n (r,q) * allow n (location n (r,q))

lemma invoice_nonneg (hr : r ∈ ambient n) :
    0 ≤ invoice n r :=
  add_nonneg (mul_nonneg (nonneg_of_mul_nonneg_right
    (zero_le_one.trans (Couple.per_prime hr).1)
    (show (0:ℝ) < r by exact_mod_cast (Cap.in_factors.mp hr).1.pos))
    (le_max_left _ _)) (sum_nonneg fun _ hq => mul_nonneg (pair_nonneg hr hq) (le_max_left _ _))

lemma invoice_total (n : ℕ) : ∑ r ∈ ambient n, invoice n r = reserve n := by
  rw [reserve,pairs,sum_product,← sum_add_distrib]
  rfl

lemma invoice_bound (hl : 0 < log n) (hr : r ∈ ambient n) :
    localMass n r * mean n (right-coordinate n r) -
      localMass n r * mean n (left-coordinate n r) ≤ invoice n r := by
  have hx := (ambient_spec hl hr).2.1
  have hm : 0 ≤ localMass n r := nonneg_of_mul_nonneg_right
    (zero_le_one.trans (Couple.per_prime hr).1)
    (show (0:ℝ) < r by exact_mod_cast (Cap.in_factors.mp hr).1.pos)
  rw [smooth_mean hl (show right-coordinate n r ≤ 33/100 by unfold right;linarith),
    smooth_mean hl (show left-coordinate n r ≤ 33/100 by unfold left;linarith),
    mul_add,mul_add,add_sub_add_comm,← mul_sub,← mul_sub,← sum_sub_distrib,mul_sum,invoice]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hm)
    (sum_le_sum fun q hq => ?_)
  rw [← mul_sub,← mul_assoc,sub_sub,sub_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pair_nonneg hr hq)

theorem each (hw : Window n (n/2) (5*n/8)) (h : GoodRows n (n/2) (5*n/8) C)
    (hc : 0 ≤ C) (hr : r ∈ ambient n) :
    reading n r * width ≤ expected (n/2) (5*n/8) * invoice n r +
      (r:ℝ)⁻¹ * (2*((n:ℝ)^right*(log n*C))) := by
  have hl : 0 < log n := by linarith only [hw.high]
  have h1 := (abs_le.mp (line_error hw h hc le_rfl hr)).2
  have h2 := (abs_le.mp (line_error hw h hc (show left ≤ right by norm_num [left,right]) hr)).1
  have h3 := mul_le_mul_of_nonneg_left (invoice_bound hl hr) (expected_range hw).1
  rw [← row_read hw hr,div_mul_cancel₀ _ width_pos.ne']
  linarith only [h1,h2,h3]

theorem on_subset (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ ambient n,
      (∑ r ∈ U, reading n r) ≤ 271/100 * bench n := by
  obtain ⟨K,hK,h⟩ := Balance.rows hg
  filter_upwards [eventually_ge_atTop 72,whole_window,scale_error K,ambient_bound,reserve_bound hg]
    with n hn hw hs ha hb ev U hu
  have hw' := (hw ev).1
  have hc : 0 ≤ K*apErr n := by unfold apErr;positivity
  have hi := sum_le_sum fun r hr => each hw' (h hw') hc (hu hr)
  rw [← sum_mul,sum_add_distrib,← mul_sum,← sum_mul] at hi
  have h1 := sum_le_sum_of_subset_of_nonneg hu (fun r hr _ => invoice_nonneg hr)
  rw [invoice_total] at h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (hb ev)) (expected_range hw').1
  rw [← mul_assoc,← bench] at h2
  have h3 := mul_le_mul_of_nonneg_right ((Anchor.harm_le hu).trans ha.1)
    (by have hl := Real.log_natCast_nonneg n;positivity :
      0 ≤ 2*((n:ℝ)^right*(log n*(K*apErr n))))
  unfold Anchor.harmonic at h3
  rw [width_exact] at hi h2
  linarith only [hi,h2,h3,hs,Hinge.size_budget hn ev,Hinge.bench_pos hn ev]

#print axioms invoice_total
#print axioms invoice_bound
#print axioms each
#print axioms on_subset

end ZwsAudit.Screened
end
