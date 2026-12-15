import ZwsCheckScreenedBend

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

theorem line_swap (hw : Window n a b) (hr : r ∈ ambient n) (z : ℝ) :
    lineSum n a b r z =
      ∑ p ∈ samples a b, logWeight p * (if r ∣ n-p then log n * bend n r (n-p) z else 0) := by
  have hl : 0 < log n := by linarith only [hw.high]
  unfold lineSum
  simp_rw [AP,mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : r ∣ n-p
  · rw [ite_eq_left h,short_bend hl (gap_pos hw hp),sum_filter,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hc := smooth_coprime hl hr (mem_filter.mp hd).2
    have he : r*d ∣ n-p ↔ d ∣ n-p := ⟨fun hh => dvd_of_mul_left_dvd hh,
      fun hh => hc.mul_dvd_of_dvd_of_dvd h hh⟩
    simp only [he]
    split <;> simp [mul_comm]
  rw [ite_eq_right h,mul_zero]
  exact sum_eq_zero fun _ _ => ite_eq_right (fun ht => h (dvd_of_mul_right_dvd ht))

def reading (n r : ℕ) :=
  log n * ∑ p ∈ samples (n/2) (5*n/8), logWeight p * signals n r (n-p)

lemma row_read (hw : Window n (n/2) (5*n/8)) (hr : r ∈ ambient n) :
    (lineSum n (n/2) (5*n/8) r right - lineSum n (n/2) (5*n/8) r left)/width =
      reading n r := by
  rw [line_swap hw hr,line_swap hw hr,← sum_sub_distrib,sum_div,reading,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [signals,weight_eq]
  split <;> ring

theorem measure (hw : Window n (n/2) (5*n/8)) :
    screenTotal n = ∑ r ∈ ambient n, reading n r := by
  rw [screenTotal,observed,observed,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ hr => row_read hw hr

#print axioms line_swap
#print axioms row_read
#print axioms measure

end ZwsAudit.Screened
end
