import ZwsCheckWindowsStrength

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def big : ℝ := 16^6 * 720

lemma single_breadth (hl : 1 ≤ log n) :
    breadth n 1 ^ 6 ≤ big * log n := by
  have hp : 0 < log n := by linarith
  have he := Real.pow_div_factorial_le_exp (log (log n)) (log_nonneg hl) 6
  rw [exp_log hp] at he
  norm_num [Nat.factorial] at he
  rw [breadth,Nat.cast_one,log_one,mul_zero,
    max_eq_left (mul_nonneg (by norm_num) (log_nonneg hl)),big]
  rcases le_total 1 (16 * log (log n)) with hu|hu
  · rw [max_eq_right hu,mul_pow]
    linarith only [he]
  rw [max_eq_left hu]
  linarith only [hl]

theorem improvement (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, scale n (breadth n 1) ≤ asymPrice ε n := by
  filter_upwards [logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop ((big / ε)^2))] with n hl hh
  have hp : 0 < log n := by linarith
  have hn : 0 ≤ big := by unfold big; positivity
  have hu : big / ε ≤ √(log n) := (le_sqrt (by positivity) hp.le).mpr hh
  have hd := (div_le_iff₀ he).mp hu
  have h1 : breadth n 1 ^ 6 * √(log n) ≤ ε * log n ^ 2 := by
    refine (mul_le_mul_of_nonneg_right ((single_breadth hl).trans
      (mul_le_mul_of_nonneg_right hd hp.le)) (sqrt_nonneg _)).trans_eq ?_
    linear_combination ε * log n * Real.sq_sqrt hp.le
  have h2 : 0 < n := by
    by_contra! h
    norm_num [show n = 0 by omega] at hl
  rw [scale,asymPrice]
  field_simp
  exact h1.trans_eq (mul_comm _ _)

theorem inherited (h : Quint.Actual) : Surplus := by
  intro D hD
  filter_upwards [improvement zero_lt_one,h D hD] with n hs ha ev hg
  have h0 := mul_le_mul_of_nonneg_left hs hD.le
  have h1 : D * asymPrice 1 n = asymPrice D n := by unfold asymPrice; ring
  have h2 : asymPrice D n < n*(centralMass n - ZwsAudit.threshold n) := ha ev hg
  rw [limitMass]
  linarith only [h0,h1,h2]

theorem previous (g : Global) (h : Coupled.Remaining) : Remaining :=
  (strength g).mpr (inherited ((Coupled.strength g).mp h))

#print axioms improvement
#print axioms inherited
#print axioms previous

end ZwsAudit.Windows
end
