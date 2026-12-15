import ZwsCheckQuarterRecombine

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

lemma cheap (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∑ r ∈ line n, price n r (endA n r) (endB n r)) ≤ 7/10000 * bench n := by
  filter_upwards [uniform_test hg (by norm_num : (0:ℝ)<1/10000) (by norm_num : (0:ℝ)<1/1000),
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

theorem tradeoff (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      386/1000 * bench n < Gate.amount n (Gate.genuine n) + tailTotal n := by
  filter_upwards [cheap hg,wide,lower hg hs,eventually_ge_atTop 72,logNatTop.eventually (eventually_gt_atTop 0)]
    with n h hw hs' hn hh ev
  have h1 := rearrange hh hw
  linarith only [h ev,hs' ev,h1,Hinge.bench_pos hn ev]

#print axioms cheap
#print axioms tradeoff

end ZwsAudit.Quarter
end
