import ZwsCheckAbelTelescope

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

def primeWeight (p : ℕ) := log p / (p:ℝ)
def weightSum (X : ℕ) := ∑ p ∈ Nat.primesLE X, primeWeight p
def toll := AnalyticNumberTheory.PrimeDistribution.mertensOneBound

lemma wt_nn (p : ℕ) : 0 ≤ primeWeight p := div_nonneg (log_nn _) (by positivity)

lemma wt_unit (p : ℕ) : primeWeight p ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl|h
  · simp [primeWeight]
  exact (div_le_one (by positivity : (0:ℝ) < p)).mpr (log_le_self (by positivity))

lemma toll_pos : 0 < toll := AnalyticNumberTheory.PrimeDistribution.mertensOneBound_pos

lemma unit_log (hz : 4 ≤ z) : 1 ≤ log z := by
  refine (le_log_iff_exp_le (by positivity : (0:ℝ) < z)).mpr (le_trans ?_
    (by exact_mod_cast hz : (4:ℝ) ≤ z))
  exact exp_one_lt_d9.le.trans (by norm_num)

theorem first_prime (hX : 1 ≤ X) : |weightSum X - log X| ≤ toll := by
  have h := AnalyticNumberTheory.PrimeDistribution.abs_mertens_one_sub_log_le
    (x:=(X:ℝ)) (by exact_mod_cast hX)
  rw [Nat.floor_natCast] at h
  exact h

theorem first_scaled (hd : d ∈ Icc 1 X) :
    |log X - log d - weightSum (X/d)| ≤ toll := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hd
  have h := AnalyticNumberTheory.PrimeDistribution.abs_mertens_one_sub_log_le
    (x:=(X:ℝ)/d) ((one_le_div (by positivity)).mpr (by exact_mod_cast hb))
  have hX : 1 ≤ X := ha.trans hb
  rw [Nat.floor_div_natCast,Nat.floor_natCast,Real.log_div (by positivity) (by positivity)] at h
  rw [abs_sub_comm]
  exact h

#print axioms unit_log
#print axioms first_prime
#print axioms first_scaled

end ZwsAudit.Abel
end
