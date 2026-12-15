import ZwsCheckCrownBox

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def unitRate (i : ℕ) := 1 / (2:ℝ)^i

theorem rate_pos (i : ℕ) : 0 < unitRate i := by unfold unitRate;positivity

lemma rate_small (C : ℝ) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, C * unitRate i < ε := by
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (C/ε) (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop t] with i hi
  rw [unitRate,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ he).mp (ht.trans_le (pow_le_pow_right₀ (by norm_num) hi))

lemma minimal_cost (i : ℕ) : ∀ᶠ n : ℕ in atTop, Even n →
    allowance n 1 ≤ unitRate i * capacityAt n ∧
    8*(n:ℝ)/Twins.cut n 5 ≤ unitRate i * capacityAt n := by
  have hu := rate_pos i
  filter_upwards [eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop (1/unitRate i)),
    cut_large 5 0 (8/unitRate i)] with n hn hl hb ev
  rw [pow_zero,mul_one] at hb
  have hs : (n:ℝ) ≤ capacityAt n := le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hx := mul_le_mul_of_nonneg_left hs hu.le
  constructor
  · refine le_trans ?_ hx
    rw [allowance,pow_one,div_le_iff₀ (lt_of_lt_of_le (by positivity) hl)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hl) hn0]
  refine le_trans ?_ hx
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hb)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hb) hn0]

#print axioms rate_small
#print axioms minimal_cost

end ZwsAudit.Crown
end
