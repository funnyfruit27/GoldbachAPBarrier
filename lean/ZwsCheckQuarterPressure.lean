import ZwsCheckQuarterMask
import ZwsCheckQuarterHeavy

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

def harmful (n r : ℕ) (α β : ℝ) :=
  (samples (n/2) (5*n/8)).filter (fun p => r ∣ n-p ∧ bad n (n-p) α β)
def debit (n p : ℕ) (α β : ℝ) := log n * logWeight p * (-psi n α β (n-p))
def debt (n r : ℕ) (α β : ℝ) :=
  ∑ p ∈ harmful n r α β, debit n p α β

lemma light_none (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ right) (hm : m.minFac = r) :
    lights n m β = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨hp,he,_,h⟩ := light_iff.mp hq
  have h1 : r ≤ q := hm ▸ Nat.minFac_le_of_dvd hp.two_le he
  have h2 := x_line hl hr
  have h3 := coord_mono hl h2.1.pos h1
  unfold right at hb
  linarith only [h,hb,h3,h2.2.1]

theorem indicator (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ right) (ha : 0 ≤ α) (hh : α < β)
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

theorem payment (hw : Window n (n/2) (5*n/8)) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ right) (ha : 0 ≤ α) (hh : α < β) :
    income n r ≤ price n r α β + debt n r α β := by
  have hl : 0 < log n := by linarith only [hw.high]
  have he : (samples (n/2) (5*n/8)).filter (fun p => p ∈ locations n r) = locations n r := by
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨(place_info h).1,h⟩⟩
  rw [income_sum,price,debt,harmful,← he,sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h1 := mul_le_mul_of_nonneg_left (indicator hl hr hb ha hh (gap_pos hw hp))
    (mul_nonneg hl.le (show 0 ≤ logWeight p from Real.log_natCast_nonneg p))
  simp only [mul_add,mul_ite,mul_one,mul_zero] at h1
  simpa only [debit,mul_ite,mul_zero,mul_assoc] using h1

theorem pressure (hg : Global) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ high n, ∀ α β : ℝ, Permitted n r δ α β →
      49/100 * bench n < (r:ℝ) * debt n r α β := by
  filter_upwards [whole_window,uniform_test hg hd (by norm_num : (0:ℝ)<1/100)]
    with n hw ht ev r hr α β hv
  obtain ⟨hr,hi⟩ := mem_filter.mp hr
  have h1 := (abs_le.mp (ht ev r hr α β hv)).2
  have h2 := mul_le_mul_of_nonneg_left
    (payment (hw ev).1 hr hv.2.2 (hd.le.trans hv.1) (sub_pos.mp (hd.trans_le hv.2.1)))
    (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [hi,h1,h2]

#print axioms indicator
#print axioms payment
#print axioms pressure

end ZwsAudit.Quarter
end
