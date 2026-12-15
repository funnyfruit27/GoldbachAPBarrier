import ZwsCheckShellAccount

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

lemma sum_stock (n : ℕ) :
    (∑ p ∈ samples (n/2) (5*n/8), stock n p) = activeMass n := by
  have h1 (r : ℕ) : income n r = log n * ∑ p ∈ samples (n/2) (5*n/8),
      logWeight p * ticket n r p := by
    have he : (samples (n/2) (5*n/8)).filter (fun p => p ∈ locations n r) = locations n r := by
      ext p
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨(place_info h).1,h⟩⟩
    rw [income_sum,← he,sum_filter]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    unfold ticket
    split <;> simp
  simp only [stock,mul_assoc,mul_sum,activeMass,h1]
  rw [sum_comm]

lemma sum_value (n : ℕ) :
    (∑ p ∈ samples (n/2) (5*n/8), value n p) =
    ∑ r ∈ line n, price n r (endA n r) (endB n r) := by
  simp only [value,price,response,mul_assoc,mul_sum]
  rw [sum_comm]

theorem net_cost (hl : 0 < log n)
    (hw : ∀ p ∈ samples (n/2) (5*n/8), room n (n-p)) :
    activeMass n + bonus n ≤
      (∑ r ∈ line n, price n r (endA n r) (endB n r)) + net n + fullCost n := by
  have h := sum_le_sum fun p hp => account hl hp (hw p hp)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_stock,sum_value] at h
  exact h

theorem tradeoff (hg : Global) (hs : Quarter.Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      419/1000 * bench n + bonus n < Gate.amount n (Gate.genuine n) + net n := by
  filter_upwards [cheap hg,wide,lower hg hs,eventually_ge_atTop 72,shell_cost hg,
    logNatTop.eventually (eventually_gt_atTop 0)] with n h hw hs' hn hq hl ev
  have h1 := net_cost hl hw
  linarith only [h ev,hs' ev,h1,Hinge.bench_pos hn ev,hq ev]

#print axioms sum_stock
#print axioms sum_value
#print axioms net_cost
#print axioms tradeoff

end ZwsAudit.Shell
end
