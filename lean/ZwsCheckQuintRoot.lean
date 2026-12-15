import ZwsCheckCenterMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def quarter (x : ℝ) := √(√x)

theorem q_nn (x : ℝ) : 0 ≤ quarter x := by unfold quarter; positivity

theorem q_mono : Monotone quarter := fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt h)

theorem q_sq {x : ℝ} (_hx : 0 ≤ x) : quarter x ^ 2 = √x := by
  rw [quarter,sq_sqrt (sqrt_nonneg x)]

theorem q_four {x : ℝ} (hx : 0 ≤ x) : quarter x ^ 4 = x := by
  rw [show 4=2*2 by rfl,pow_mul,q_sq hx,sq_sqrt hx]

theorem q_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    quarter (x*y) = quarter x * quarter y := by
  rw [quarter,quarter,quarter,sqrt_mul hx,sqrt_mul (sqrt_nonneg x)]

theorem log_est {x : ℝ} (hx : 1 ≤ x) : log x ^ 5 ≤ 122880 * quarter x := by
  have h0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h := Real.pow_div_factorial_le_exp (log x / 4)
    (div_nonneg (log_nonneg hx) (by norm_num)) 5
  have hq : 0 < quarter x := by unfold quarter; positivity
  have he : exp (log x / 4) = quarter x := by
    have hh : log x / 4 = log (quarter x) := by
      have e := Real.log_pow (quarter x) 4
      rw [q_four h0.le] at e
      norm_num at e
      linarith
    rw [hh,Real.exp_log hq]
  rw [he] at h
  norm_num [Nat.factorial] at h
  linarith

lemma q_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^4-y^4 ≤ 4*x^3*(x-y) := by
  have h : 0 ≤ (x-y)^2 * (3*x^2+2*x*y+y^2) := by positivity
  linarith

lemma parcel (d : ℕ) (hZ : 0 ≤ Z) :
    quarter (Z/(d+1:ℝ))^3 ≤ 4*quarter Z ^ 3 * (quarter (d+1:ℝ)-quarter d) := by
  have hd : 0 < (d:ℝ)+1 := by positivity
  have h := q_step (q_nn ((d:ℝ)+1)) (q_nn d)
  rw [q_four hd.le,q_four (by positivity)] at h
  have he : quarter (Z/(d+1:ℝ))*quarter (d+1:ℝ) = quarter Z := by
    rw [← q_mul (by positivity),div_mul_cancel₀ _ hd.ne']
  have hu := mul_le_mul_of_nonneg_left h (pow_nonneg (q_nn (Z/(d+1:ℝ))) 3)
  rw [← he, mul_pow (quarter (Z/(d+1:ℝ)))]
  linarith
#print axioms q_four
#print axioms log_est
#print axioms parcel

end ZwsAudit.Quint
end
