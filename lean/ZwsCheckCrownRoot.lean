import ZwsCheckSweepMain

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

def degree (i : ℕ) := 16*depthAt i

lemma degree_pos (i : ℕ) : 12 ≤ degree i := by
  unfold degree depthAt
  omega

def border (n i : ℕ) := Nat.findGreatest (fun y : ℕ => y ^ degree i ≤ n) n

lemma border_upper (n i : ℕ) : border n i ^ degree i ≤ n := by
  refine Nat.findGreatest_spec (P:=fun y => y ^ degree i ≤ n) (Nat.zero_le n) ?_
  have hi : degree i ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 12) (degree_pos i)).ne'
  rw [zero_pow hi]
  exact Nat.zero_le _

lemma border_lower (n i : ℕ) : n < (border n i + 1) ^ degree i := by
  by_contra! h
  have hi : degree i ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 12) (degree_pos i)).ne'
  have ht := (Nat.le_self_pow hi _).trans h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (border n i)) ht h

lemma border_eventually (i u : ℕ) : ∀ᶠ n : ℕ in atTop, u ≤ border n i := by
  filter_upwards [eventually_ge_atTop u,eventually_ge_atTop (u ^ degree i)] with n h1 h2
  exact Nat.le_findGreatest h1 h2

lemma border_mature (hy : 4 ≤ border n i) : border n i ^ 12 ≤ n :=
  (Nat.pow_le_pow_right (by omega : 0 < border n i) (degree_pos i)).trans (border_upper n i)

lemma border_ratio (hn : 1 ≤ n) (hy : 4 ≤ border n i) :
    log n / log (border n i) ≤ 2*degree i := by
  have h1 : (1:ℝ) < border n i := by exact_mod_cast (by omega : 1 < border n i)
  have ht : ((border n i+1:ℕ):ℝ) ≤ (border n i:ℝ)^2 := by
    exact_mod_cast (show border n i+1 ≤ border n i^2 by nlinarith)
  have h2 : (n:ℝ) ≤ ((border n i+1:ℕ):ℝ) ^ degree i :=
    by exact_mod_cast (border_lower n i).le
  have hx := Real.log_le_log (by positivity)
    (h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _))
  rw [Real.log_pow,Real.log_pow] at hx
  push_cast at hx
  rw [div_le_iff₀ (Real.log_pos h1)]
  linarith only [hx]

#print axioms border_upper
#print axioms border_lower
#print axioms border_ratio

end ZwsAudit.Crown
end
