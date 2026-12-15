import ZwsCheckQuarterData

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def channel (n a b r : ℕ) (z : ℝ) :=
  ∑ d ∈ Hinge.cutoff n z,
    Hinge.coeff n z d * AP n (samples a b) logWeight (r*d)

lemma x_line (hl : 0 < log n) (hr : r ∈ line n) :
    r.Prime ∧ 1/4 < coordinate n r ∧ coordinate n r ≤ 499/1000 ∧ n.Coprime r := by
  obtain ⟨h1,h2,h3,h4⟩ := Cap.in_factors.mp hr
  exact ⟨h1,not_le.mp (mt (coordinate_le hl h1.pos).mp h2.not_ge),
    (coordinate_le hl h1.pos).mpr h3,h4⟩

lemma below (hl : 0 < log n) (hr : r ∈ line n)
    (hz : coordinate n r + Z ≤ right) (hd : d ∈ Hinge.cutoff n Z) :
    r.Coprime d := by
  obtain ⟨hp,hx,_⟩ := x_line hl hr
  have hd1 := (mem_Icc.mp hd).1
  have hh := (in_range hl hd1).mp hd
  apply hp.coprime_iff_not_dvd.mpr
  intro he
  have h1 := coord_mono hl hp.pos (Nat.le_of_dvd hd1 he)
  unfold right at hz
  linarith

lemma channel_eq (hw : Window n a b) (hr : r ∈ line n)
    (hz : coordinate n r + Z ≤ right) :
    channel n a b r Z = ∑ p ∈ samples a b, logWeight p *
      (if r ∣ n-p then log n * Hinge.mark n (ramp Z) (n-p) else 0) := by
  have hl : 0 < log n := by linarith only [hw.high]
  unfold channel
  simp_rw [AP,mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : r ∣ n-p
  · rw [ite_eq_left h,Hinge.short_mark hl (gap_pos hw hp),sum_filter,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hc := below hl hr hz hd
    have he : r*d ∣ n-p ↔ d ∣ n-p := ⟨fun hh => dvd_of_mul_left_dvd hh,
      fun hh => hc.mul_dvd_of_dvd_of_dvd h hh⟩
    simp only [he]
    split <;> simp [mul_comm]
  rw [ite_eq_right h,mul_zero]
  exact sum_eq_zero fun _ _ => ite_eq_right (fun ht => h (dvd_of_mul_right_dvd ht))

theorem channel_error (hw : Window n a b) (h : GoodRows n a b C)
    (hc : 0 ≤ C) (hz : coordinate n r + Z ≤ right) (hr : r ∈ line n) :
    |channel n a b r Z - expected a b * (localMass n r * Hinge.average n Z)| ≤
      (r:ℝ)⁻¹ * ((n:ℝ)^right * (log n*C)) := by
  have hn : 2 ≤ n := by have := hw.large;omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl : 0 < log n := by linarith only [hw.high]
  obtain ⟨hp,hx,_⟩ := x_line hl hr
  have hr' := hp.pos
  have hs := root_range hw (show right ≤ 1/2 by norm_num [right])
  rw [channel,main_rewrite,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Hinge.cutoff n Z, log n * C := by
      refine sum_le_sum fun d hd => ?_
      have hd1 := (mem_Icc.mp hd).1
      have h2 : r*d ≤ a := by
        have h3 := (coordinate_le hl (Nat.mul_pos hr' hd1)).mp
          (show coordinate n (r*d) ≤ right by rw [coord_mul n hr' hd1]; linarith only [hz,(in_range hl hd1).mp hd])
        exact_mod_cast h3.trans hs
      have he := h b hw.sorted le_rfl _ (Nat.mul_pos hr' hd1) h2
      have h4 := coeff_bound hl (show Z ≤ 1 by unfold right at hz;linarith) hd
      have ht (x : ℝ) : expected a b * (localMass n r * (x * localMass n d)) =
          x * (expected a b * localMass n (r*d)) := by
        rw [mass_mult n (below hl hr hz hd)]
        ring
      rw [ht,← mul_sub,abs_mul]
      exact mul_le_mul h4 he (abs_nonneg _) hl.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc (r:ℝ)⁻¹,Hinge.cutoff,Nat.card_Icc,Nat.add_sub_cancel]
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ log n*C)
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [← div_eq_inv_mul,le_div_iff₀ (by exact_mod_cast hr' : (0:ℝ)<r)]
      have h1 := Real.rpow_le_rpow_of_exponent_le hn1 hz
      rw [Real.rpow_add (zero_lt_one.trans_le hn1),power_coord hn hr',mul_comm] at h1
      exact h1

#print axioms x_line
#print axioms below
#print axioms channel_eq
#print axioms channel_error

end ZwsAudit.Quarter
end
