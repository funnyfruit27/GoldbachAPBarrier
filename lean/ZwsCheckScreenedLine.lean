import ZwsCheckScreenedShift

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

def lineSum (n a b r : ℕ) (z : ℝ) :=
  ∑ d ∈ smoothSet n (z-coordinate n r),
    Hinge.coeff n (z-coordinate n r) d * AP n (samples a b) logWeight (r*d)
def observed (n a b : ℕ) (z : ℝ) := ∑ r ∈ ambient n, lineSum n a b r z
def screenTotal (n : ℕ) :=
  (observed n (n/2) (5*n/8) right - observed n (n/2) (5*n/8) left) / width

lemma power_coord (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (n:ℝ)^(coordinate n r) = r := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn1
  have hr1 : (0:ℝ) < r := by exact_mod_cast hr
  rw [Real.rpow_def_of_pos (by linarith : (0:ℝ)<n),coordinate,
    mul_div_cancel₀ _ hl.ne',Real.exp_log hr1]

lemma coeff_bound (hl : 0 < log n) (hz : Z ≤ 1) (hd : d ∈ Hinge.cutoff n Z) :
    |Hinge.coeff n Z d| ≤ log n := by
  have hd1 := (mem_Icc.mp hd).1
  have hd0 := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd1)
  have h1 := (div_le_iff₀ hl).mp ((in_range hl hd1).mp hd)
  rw [Hinge.coeff,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr h1) (Zero.mob_le d)).trans
    ((sub_le_self _ hd0).trans (mul_le_of_le_one_left hl.le hz))

theorem line_error (hw : Window n a b) (h : GoodRows n a b C)
    (hc : 0 ≤ C) (hz : Z ≤ right) (hr : r ∈ ambient n) :
    |lineSum n a b r Z - expected a b * (localMass n r * mean n (Z-coordinate n r))| ≤
      (r:ℝ)⁻¹ * ((n:ℝ)^right * (log n*C)) := by
  have hn : 2 ≤ n := by have := hw.large;omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl : 0 < log n := by linarith only [hw.high]
  obtain ⟨hp,hx,_⟩ := ambient_spec hl hr
  have hr' := hp.pos
  have hs := root_range hw (show right ≤ 1/2 by norm_num [right])
  rw [lineSum,mean,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ smoothSet n (Z-coordinate n r), log n * C := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hs'⟩ := mem_filter.mp hd
      have hd1 := (mem_Icc.mp hd).1
      have hd2 := (shift hl hr' hd1).mpr hd
      have h2 : r*d ≤ a := by
        have h3 := (coordinate_le hl (Nat.mul_pos hr' hd1)).mp
          (((in_range hl (Nat.mul_pos hr' hd1)).mp hd2).trans hz)
        exact_mod_cast h3.trans hs
      have he := h b hw.sorted le_rfl _ (Nat.mul_pos hr' hd1) h2
      have h4 := coeff_bound hl (show Z-coordinate n r ≤ 1 by unfold right at hz;linarith) hd
      have ht (x : ℝ) : expected a b * (localMass n r * (x * localMass n d)) =
          x * (expected a b * localMass n (r*d)) := by
        rw [mass_mult n (smooth_coprime hl hr hs')]
        ring
      rw [ht,← mul_sub,abs_mul]
      exact mul_le_mul h4 he (abs_nonneg _) hl.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc (r:ℝ)⁻¹]
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ log n*C)
      have h1 := card_le_card (filter_subset (Smooth n) (Hinge.cutoff n (Z-coordinate n r)))
      rw [Hinge.cutoff,Nat.card_Icc,Nat.add_sub_cancel] at h1
      have h2 := (Nat.cast_le (α:=ℝ)).mpr h1
      refine h2.trans ((Nat.floor_le (by positivity)).trans ?_)
      rw [Real.rpow_sub (zero_lt_one.trans_le hn1),power_coord hn hr',div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hz) (by positivity)

theorem error (hw : Window n a b) (h : GoodRows n a b C)
    (hc : 0 ≤ C) (hz : Z ≤ right) (hm : Anchor.harmonic (ambient n) ≤ 11/10) :
    |observed n a b Z - expected a b * projected n Z| ≤
      11/10 * ((n:ℝ)^right * (log n*C)) := by
  have hl : 0 < log n := by linarith only [hw.high]
  rw [observed,projected,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ hr =>
    line_error hw h hc hz hr)).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

#print axioms power_coord
#print axioms line_error
#print axioms error

end ZwsAudit.Screened
end
