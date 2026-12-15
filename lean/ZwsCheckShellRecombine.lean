import ZwsCheckShellPartner
import ZwsCheckShellTotal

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

def activeMass (n : ℕ) := ∑ r ∈ line n, income n r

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

def tailValue (n r : ℕ) := log n * ∑ p ∈ samples (n/2) (5*n/8),
    logWeight p * outstanding n r (n-p)
def tailTotal (n : ℕ) := ∑ r ∈ line n, tailValue n r

theorem rearrange (hl : 0 < log n) (hm : ∀ p ∈ samples (n/2) (5*n/8), room n (n-p)) :
    activeMass n ≤ (∑ r ∈ line n, price n r (endA n r) (endB n r)) + tailTotal n := by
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
  simp only [activeMass,h1,price,tailTotal,tailValue,← mul_sum,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [sum_comm,sum_comm (s:=line n),sum_comm (s:=line n),← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum,← mul_sum,← mul_sum,← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (together hl hp (hm p hp)) (Real.log_natCast_nonneg p)

#print axioms together
#print axioms rearrange

lemma cheap (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∑ r ∈ line n, price n r (endA n r) (endB n r)) ≤ 7/10000 * bench n := by
  filter_upwards [uniform_test hg gap_pos (by norm_num : (0:ℝ)<1/1000),
    logNatTop.eventually (eventually_gt_atTop 0),line_mass,eventually_ge_atTop 72] with n h hw ha hn ev
  have h1 := hw
  calc
    _ ≤ ∑ r ∈ line n, 1/1000 * bench n * (r:ℝ)⁻¹ := by
      refine sum_le_sum fun r hr => ?_
      have hp : (0:ℝ) < r := by exact_mod_cast (x_line h1 hr).1.pos
      rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
      exact (abs_le.mp (h ev r hr _ _ (ends h1 hr))).2
    _ = 1/1000 * bench n * Anchor.harmonic (line n) := by rw [Anchor.harmonic,mul_sum]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left ha (Hinge.bench_pos hn ev).le]

#print axioms cheap

end ZwsAudit.Shell
end
