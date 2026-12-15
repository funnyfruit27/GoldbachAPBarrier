import ZwsCheckShellTriple
import ZwsCheckQuarterTrade

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Cap
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def gap : ℝ := 1/100000000000000
def edge : ℝ := 1/2 - 10 * gap
def lowerEnd : ℝ := 1/2 - 5 * gap
def upperEnd : ℝ := 1/2 - gap
def strip (n : ℕ) := factorsAt n edge (1-lowerEnd)
def medium (n : ℕ) := factorsAt n gap (1/4)
def bottom (n : ℕ) := factorsAt n 0 gap
def small (n : ℕ) := factorsAt n 0 (1/4)
def penalty (n q : ℕ) := min 1 (coordinate n q / gap)
def feeSum (n : ℕ) := ∑ q ∈ small n, penalty n q * (q:ℝ)⁻¹

lemma gap_pos : 0 < gap := by norm_num [gap]
lemma edge_pos : 0 < edge := by norm_num [edge,gap]
lemma short : 0 < lowerEnd ∧ lowerEnd < upperEnd ∧ upperEnd < 1/2 := by
  norm_num [lowerEnd,upperEnd,gap]

lemma penalty_nn (n q : ℕ) : 0 ≤ penalty n q := by
  exact le_min zero_le_one (div_nonneg
    (div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg n)) gap_pos.le)

lemma strip_sum :
    ∀ᶠ n : ℕ in atTop, Anchor.harmonic (strip n) ≤ 50 * gap := by
  filter_upwards [Flip.upper_recip edge_pos
      (by norm_num [edge,lowerEnd,gap] : edge ≤ 1-lowerEnd) gap_pos] with n h
  have h1 := Real.log_le_sub_one_of_pos
    (show 0 < (1-lowerEnd)/edge by norm_num [lowerEnd,edge,gap])
  exact h.trans (by simp only [lowerEnd,edge,gap] at h1 ⊢; linarith only [h1])

lemma ratio_log : log ((1/4)/gap) < 50 := by
  have h1 := Real.log_lt_log (by norm_num [gap] : 0 < (1/4)/gap)
    (by norm_num [gap] : (1/4)/gap < (2:ℝ)^50)
  rw [log_pow] at h1
  linarith only [h1,Real.log_two_lt_d9]

lemma mid_sum :
    ∀ᶠ n : ℕ in atTop, Anchor.harmonic (medium n) ≤ 51 := by
  filter_upwards [Flip.upper_recip gap_pos (by norm_num [gap] : gap ≤ 1/4)
    (show (0:ℝ)<1 by norm_num)] with n h
  exact h.trans (by linarith only [ratio_log])

#print axioms strip_sum
#print axioms ratio_log
#print axioms mid_sum

end ZwsAudit.Shell
end
