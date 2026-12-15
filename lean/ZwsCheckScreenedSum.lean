import ZwsCheckScreenedSigns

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

def penalty (n r m : ℕ) := if Risk n r m then -weight n r m else 0
def whole (n r : ℕ) :=
  log n * ∑ p ∈ samples (n/2) (5*n/8), logWeight p * penalty n r (n-p)
def loss (n : ℕ) := ∑ r ∈ ambient n, whole n r

theorem keeps_sign (hl : 0 < log n) (hr : r ∈ ambient n)
    (hm : 0 < n-p) :
    (if p ∈ locations n r then (1:ℝ) else 0) ≤ signals n r (n-p) + penalty n r (n-p) := by
  by_cases h : p ∈ locations n r
  · obtain ⟨h1,h2⟩ := earned hl hr h
    rw [ite_eq_left h,h1,penalty,ite_eq_right h2,add_zero]
  rw [ite_eq_right h,penalty]
  split
  · rename_i hh
    have hd := (large_spec.mp hh.1).2.1
    rw [signals,ite_eq_left hd,add_neg_cancel]
  rename_i hh
  rw [add_zero]
  exact le_of_not_gt fun ht => hh (risk_if_neg hl hm (Nat.sub_le n p) hr ht)

theorem paid (hw : Window n (n/2) (5*n/8)) (hr : r ∈ ambient n) :
    income n r ≤ reading n r + whole n r := by
  have hl : 0 < log n := by linarith only [hw.high]
  have hh : locations n r ⊆ samples (n/2) (5*n/8) := fun p hp => (place_info hp).1
  rw [income_sum,reading,whole,← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hl.le
  have he : (samples (n/2) (5*n/8)).filter (fun p => p ∈ locations n r) = locations n r := by
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hh h,h⟩⟩
  rw [← he,sum_filter]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_add]
  have hi := mul_le_mul_of_nonneg_left (keeps_sign hl hr (gap_pos hw hp))
    (show 0 ≤ logWeight p from Real.log_natCast_nonneg p)
  by_cases ht : p ∈ locations n r <;> simpa [ht] using hi

theorem coupled (hw : Window n (n/2) (5*n/8)) : stock n ≤ screenTotal n + loss n := by
  rw [stock,measure hw,loss,← sum_add_distrib]
  exact sum_le_sum (fun r hr => paid hw hr)

theorem tradeoff (hg : Global) (hs : Gate.Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      64/1000 * bench n < Gate.amount n (Gate.genuine n) + loss n := by
  filter_upwards [whole_window,inequality hg hs,total_upper hg] with n hw hi hu ev
  linarith only [hi ev,hu ev,coupled (hw ev).1]

#print axioms keeps_sign
#print axioms paid
#print axioms coupled
#print axioms tradeoff

end ZwsAudit.Screened
end
