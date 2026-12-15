import ZwsCheckCenterEstimate

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma tiny (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → tol n 1 ≤ ε * bench n := by
  filter_upwards [eventually_ge_atTop 72,
    logNatTop.eventually (eventually_ge_atTop (9/ε))] with n hn hl ev
  have h1 := (div_le_iff₀ he).mp hl
  have h2 := (by positivity : (0:ℝ)<9/ε).trans_le hl
  rw [tol,pow_one,div_le_iff₀ h2]
  linarith only [mul_le_mul_of_nonneg_right h1 (Hinge.bench_pos hn ev).le,
    Hinge.size_budget hn ev]

lemma error (g : Global) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ z : ℝ, z ≤ 1/2-δ →
      |Hinge.score n (n/2) (5*n/8) (ramp z) - expected (n/2) (5*n/8) * Hinge.average n z| ≤
        tol n 1 := by
  obtain ⟨K,hK,hr⟩ := Balance.rows g
  filter_upwards [Hinge.slow K (3+1) hd,whole_window,eventually_ge_atTop 2] with n h hw hn ev z hz
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp := ap_bound (hw ev).1 (hr (hw ev).1) (by rw [apErr]; positivity)
    (by linarith only [hz,hd] : z ≤ 1/2)
  rw [pow_add,← mul_assoc] at h
  have h3 := save_power (by omega : 1 ≤ n) (Real.log_pos (by exact_mod_cast hn))
    (x:=z+1/2) (K:=K*Real.log n^3) (y:=δ) (j:=1) (by linarith only [hz]) h
  rw [Real.rpow_add hn0,← Real.sqrt_eq_rpow] at h3
  exact hp.trans ((le_of_eq (by unfold apErr;ring)).trans h3)

lemma uniform_main (g : Global) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ z : ℝ, δ ≤ z →
      |expected (n/2) (5*n/8) * Hinge.average n z - bench n| ≤ tol n 1 := by
  obtain ⟨D,hD,hm⟩ := decay g hd
  filter_upwards [Hinge.slow D 1 (by positivity : 0 < δ/8),whole_window,
    eventually_ge_atTop 2] with n h hw hn ev z hz
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4 := save_power (by omega : 1 ≤ n) (Real.log_pos (by exact_mod_cast hn))
    (x:=1+(-(δ/8))) (y:=δ/8) (j:=1) (by linarith) h
  rw [Real.rpow_add hn0,Real.rpow_one] at h4
  rw [bench,← mul_sub,abs_mul,abs_of_nonneg (expected_range (hw ev).1).1]
  refine (mul_le_mul (expected_range (hw ev).1).2
    (hm _ _ hn ev hz) (abs_nonneg _) (Nat.cast_nonneg n)).trans ?_
  rw [mul_left_comm]
  exact h4

#print axioms tiny
#print axioms error
#print axioms uniform_main

end ZwsAudit.Center
end
