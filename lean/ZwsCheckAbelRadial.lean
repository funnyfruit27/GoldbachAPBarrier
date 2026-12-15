import ZwsCheckAbelStripAll

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def intensity (z Q a : ℕ) := sm (Crown.screen z*a) (Q/a)^2
def energyAt (z Q : ℕ) := ∑ a ∈ words z Q, (a:ℝ)⁻¹ * intensity z Q a

lemma intensity_nn (z Q a : ℕ) : 0 ≤ intensity z Q a := sq_nonneg _

theorem weight_piece :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, Room z n → Q ≤ n →
      ∑ d ∈ words z Q, log d * ((d:ℝ)⁻¹ * intensity z Q d) ≤
        C * log z * ∑ a ∈ words z Q, (a:ℝ)⁻¹ := by
  obtain ⟨C,hC,h⟩ := average
  refine ⟨C,hC,?_⟩
  intro z n Q r hQ
  refine (strip_all z Q _ (intensity_nn z Q)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ht := (mem_Icc.mp (in_word ha)).1
  have hu : a * (Q/a) ≤ n := by rw [mul_comm]; exact (Nat.div_mul_le_self Q a).trans hQ
  rw [mul_comm (C * log z)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx := h r ht hu
  simp only [intensity,← Nat.div_div_eq_div_mul,← mul_assoc (Crown.screen z)]
  exact hx

lemma split_log (ha : a ∈ Icc 1 Q) :
    log Q ≤ log (Q/a:ℕ) + 1 + log a := by
  obtain ⟨ha,hq⟩ := mem_Icc.mp ha
  have hn := ha.trans hq
  have hx : 1 ≤ Q/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hq)
  have hf : (Q:ℝ)/a < (Q/a:ℕ) + (1:ℝ) := by
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using
      Nat.lt_floor_add_one ((Q:ℝ)/a)
  have hv : (Q:ℝ)/a ≤ (Q/a:ℕ) * (2:ℝ) := by
    have ht : (1:ℝ) ≤ (Q/a:ℕ) := by exact_mod_cast hx
    linarith
  have hh := log_le_log (by positivity) hv
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at hh
  linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

#print axioms weight_piece
#print axioms split_log

end ZwsAudit.Abel
end
