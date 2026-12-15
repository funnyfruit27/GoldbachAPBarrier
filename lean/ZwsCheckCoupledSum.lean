import ZwsCheckCoupledWeight

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma form_bound (hn : 1 < n) (hd : d ∈ band n) :
    form d n ≤ 3932160 / log n ^ 4 * quarter (ratio n d) ^ 3 := by
  have h := (in_band hd).2.2
  have hu := log_est h
  have hv : 1 ≤ quarter (ratio n d) := by
    have hh := q_mono h
    simpa only [show quarter 1 = 1 by simp [quarter]] using hh
  have hx : quarter (ratio n d) ≤ quarter (ratio n d)^3 := by
    simpa using pow_le_pow_right₀ hv (by decide : 1 ≤ 3)
  rw [form_eq hn hd,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hu,hx]) (by positivity)

def fullCap (n : ℕ) := 15728640 * √(n:ℝ) / log n ^ 4

lemma forms (hn : 1 < n) : ∑ d ∈ band n, form d n ≤ fullCap n := by
  refine (sum_le_sum (fun _ h => form_bound hn h)).trans ?_
  rw [← mul_sum,band]
  have h := mul_le_mul_of_nonneg_left (parcel_sum (sqrt_nonneg (n:ℝ)))
    (by positivity : (0:ℝ) ≤ 3932160 / log n ^ 4)
  exact h.trans_eq (by rw [fullCap];ring)

def joint (n a b : ℕ) :=
  ∑ e ∈ band n, ∑ d ∈ band n, (mob e * mob d) * jointError n a b e d

def crtCost (n : ℕ) := 4 * 15728640^2 * (n:ℝ) / log n ^ 8

theorem total_crt (hn : 1 < n) (ha : a ≤ b) (hb : b ≤ n) :
    |joint n a b| ≤ crtCost n := by
  have hp : 0 ≤ ∑ d ∈ band n, form d n := sum_nonneg fun _ _ => form_nn _ _
  calc
    _ ≤ ∑ e ∈ band n, ∑ d ∈ band n, 4 * form d n * form e n := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun e he => ?_))
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun d hd => ?_))
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le e)).trans (Zero.mob_le d))).trans
          (weighted_crt (in_band he).1 (in_band hd).1 ha hb)
    _ = 4 * (∑ d ∈ band n, form d n)^2 := by
      simp_rw [← sum_mul,← mul_sum]
      ring
    _ ≤ 4 * fullCap n ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (forms hn) 2) (by norm_num)
    _ = crtCost n := by
      rw [fullCap,div_pow,mul_pow,sq_sqrt (by positivity : (0:ℝ)≤n),crtCost]
      ring

#print axioms forms
#print axioms total_crt

end ZwsAudit.Coupled
end
