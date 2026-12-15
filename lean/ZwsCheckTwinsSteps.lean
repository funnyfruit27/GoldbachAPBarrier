import ZwsCheckTwinsTail

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cut (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => Nat.sqrt (cut n i)

lemma cut_drop (n i : ℕ) : cut n (i+1) ≤ cut n i := Nat.sqrt_le_self _

lemma cut_dec (n : ℕ) : Antitone (cut n) := antitone_nat_of_succ_le (cut_drop n)

lemma cut_below (n i : ℕ) : cut n i ≤ n := (cut_dec n (Nat.zero_le i)).trans_eq rfl

theorem brackets (n i : ℕ) :
    cut n i ^ (2^i) ≤ n ∧ n < (cut n i + 1) ^ (2^i) := by
  induction i with
  | zero => simp [cut]
  | succ i hi =>
    rw [pow_succ',pow_mul,pow_mul]
    have he : cut n (i+1) ^ 2 ≤ cut n i := by rw [cut,sq];exact Nat.sqrt_le _
    have hh : cut n i + 1 ≤ (cut n (i+1) + 1) ^ 2 := by
      rw [cut,sq]
      exact Nat.succ_le_of_lt ((Nat.sqrt_lt).mp (Nat.lt_succ_self _))
    exact ⟨(Nat.pow_le_pow_left he _).trans hi.1,hi.2.trans_le (Nat.pow_le_pow_left hh _)⟩

lemma log_ratio (hn : 1 ≤ n) (hz : 4 ≤ cut n i) :
    log n / log (cut n i) ≤ (2:ℝ)^(i+1) := by
  have h1 : (1:ℝ) < cut n i := by exact_mod_cast (by omega : 1 < cut n i)
  have ht : ((cut n i+1:ℕ):ℝ) ≤ (cut n i:ℝ)^2 := by
    exact_mod_cast (show cut n i+1 ≤ cut n i^2 by nlinarith)
  have h2 : (n:ℝ) ≤ ((cut n i+1:ℕ):ℝ) ^ (2^i) := by exact_mod_cast (brackets n i).2.le
  have hx := Real.log_le_log (by positivity)
    (h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _))
  rw [Real.log_pow,Real.log_pow] at hx
  push_cast at hx
  rw [div_le_iff₀ (Real.log_pos h1),pow_succ]
  linarith only [hx]

lemma mature (hi : 4 ≤ i) (hz : 4 ≤ cut n i) : cut n i ^ 12 ≤ n :=
  (Nat.pow_le_pow_right (by omega : 0 < cut n i)
    (le_trans (by decide : 12 ≤ (2:ℕ)^4) (Nat.pow_le_pow_right (by decide) hi))).trans (brackets n i).1

#print axioms brackets
#print axioms log_ratio
#print axioms mature

end ZwsAudit.Twins
end
