import ZwsCheckRougherHeavy

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma price_power (α : ℝ) (U : Finset ℕ) :
    ∏ p ∈ U, (1 + (p:ℝ)^α * (8/p)) ≤
      (∏ p ∈ U, (1 + (p:ℝ)^α * (2/p)))^4 := by
  rw [← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
  let t := (p:ℝ)^α * (2/p)
  have ht : 0 ≤ t := by unfold t; positivity
  calc
    _ = 1 + 4*t := by unfold t;ring
    _ ≤ (1+t)^4 := by
      nlinarith only [sq_nonneg t,pow_nonneg ht 3,pow_nonneg ht 4]

theorem heavy_cost : ∀ᶠ n : ℕ in atTop, ∀ z α, ScaleFits n z α → ∀ U, tiny z U →
    ∀ Q : ℕ, (Q:ℝ)^(α/2:ℝ) * (4356 * envelope n ^ 14 * price n (heavy (modulus U) Q)) ≤
      log n ^ 40 := by
  obtain ⟨x,C,_,hx⟩ := Rise.mertens_global
  let K := exp (2*(x+C))
  have hk : 0 < K := exp_pos _
  filter_upwards [eventually_ge_atTop (3:ℕ),logNatTop.eventually (eventually_gt_atTop 1),
    cost_exp (K^4) (by positivity)] with n hn hl hc z α ht U hs Q
  have hr := price_heavy (mod_pos hs.primes) ht.alpha Q n
  rw [hAtom_product α hs.primes] at hr
  let f (p : ℕ) : ℝ := (p:ℝ)^α * (2/p)
  have he := exponent_total hs ht.positive ht.top ht.alpha hl ht.width
  have hu := (abs_le.mp (hx n hn)).2
  have hb : ∏ p ∈ U, (1 + f p) ≤ K * log n ^ 6 := by
    refine (Real.prod_one_add_le_exp_sum U (f:=f) (fun i => by unfold f;positivity)).trans ?_
    calc
      _ ≤ exp (2*(x+C) + (↑(6:ℕ):ℝ)*log (log n)) := exp_le_exp.mpr
        (he.trans (by norm_num;linarith only [hu]))
      _ = _ := by rw [exp_add,exp_nat_mul,exp_log (by linarith : 0 < log n)]
  have h4 := (hr.trans (price_power α U)).trans (pow_le_pow_left₀
    (prod_nonneg fun p _ => by unfold f; positivity) hb 4)
  rw [mul_left_comm]
  calc
    _ ≤ 4356 * envelope n ^ 14 * (K * log n ^ 6)^4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4356 * K^4 * envelope n ^ 14 * log n ^ 6 * log n ^ 18 := by ring
    _ ≤ log n ^ 22 * log n ^ 18 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

#print axioms price_power
#print axioms heavy_cost

end ZwsAudit.Rougher
end
