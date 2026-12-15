import ZwsCheckRougherFine

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure ScaleFits (n z : ℕ) (α : ℝ) : Prop where
  positive : 1 ≤ z
  top : z ≤ n
  alpha : 0 ≤ α
  width : 2 * (log z * α) ≤ log (log (log n))

theorem refined_price : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 3 ≤ n → 1 < log n →
    ∀ z : ℕ, ∀ α : ℝ, ScaleFits n z α → ∀ U, tiny z U → ∀ Q : ℕ,
      (Q:ℝ)^α * price n (dropped (modulus U) Q) ≤ K * log n ^ 6 := by
  obtain ⟨x,C,_,hx⟩ := Rise.mertens_global
  refine ⟨exp (2*(x+C)),exp_pos _,fun n hn hl z α ht U hs Q => ?_⟩
  have hr := rankin (mod_pos hs.primes) ht.alpha Q n
  rw [atom_product α hs.primes] at hr
  refine hr.trans ?_
  let f (p : ℕ) : ℝ := (p:ℝ)^α * (2/p)
  have he := exponent_total hs ht.positive ht.top ht.alpha hl ht.width
  have hu := (abs_le.mp (hx n hn)).2
  refine (Real.prod_one_add_le_exp_sum U (f:=f) (fun i => by unfold f;positivity)).trans ?_
  calc
    _ ≤ exp (2*(x+C) + (↑(6:ℕ):ℝ)*log (log n)) := exp_le_exp.mpr
      (he.trans (by norm_num;linarith only [hu]))
    _ = _ := by rw [exp_add,exp_nat_mul,exp_log (by linarith : 0 < log n)]

def slack (n Q : ℕ) (j : ℕ) (α : ℝ) :=
  ((22 + 2*j:ℕ):ℝ) * log (log n) ≤ log Q * α

theorem slack.pay (hs : slack n Q j α) (hl : 1 < log n) (hq : 1 ≤ Q) :
    log n ^ (22+2*j) ≤ (Q:ℝ)^α := by
  have hh := exp_le_exp.mpr hs
  rwa [exp_nat_mul,exp_log (by linarith : 0 < log n),
    ← Real.rpow_def_of_pos (by positivity : (0:ℝ)<Q)] at hh

lemma cost_exp : ∀ K : ℝ, 0 < K → ∀ᶠ n : ℕ in atTop,
    4356 * K * envelope n ^ 14 * log n ^ 6 ≤ log n ^ 22 := by
  intro K hK
  let A := (1+Zero.cap) * 3
  have ha : 0 ≤ A := by have := Zero.cap_nn;unfold A;positivity
  filter_upwards [logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (4356*K*A^14))] with n hl hu
  have h : envelope n ≤ A * log n := by
    have := Zero.cap_nn
    calc
      _ ≤ (1+Zero.cap) * (3 * log n) := mul_le_mul_of_nonneg_left
        (by linarith only [hl]) (by positivity)
      _ = _ := by unfold A;ring
  have hp := log_nn n
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (env_nn _) h 14) (by positivity : 0 ≤ 4356*K))
    (by positivity : 0 ≤ log n ^ 6)).trans ?_
  have ht := mul_le_mul_of_nonneg_right
    (hu.trans (show log n ≤ log n ^ 2 by nlinarith only [hl]))
    (by positivity : 0 ≤ log n ^ 20)
  calc
    _ = (4356*K*A^14) * log n ^ 20 := by ring
    _ ≤ _ := ht.trans_eq (by ring)

#print axioms refined_price
#print axioms slack.pay
#print axioms cost_exp

end ZwsAudit.Rougher
end
