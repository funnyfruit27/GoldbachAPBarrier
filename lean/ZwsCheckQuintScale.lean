import ZwsCheckQuintForm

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

lemma form_eq (hn : 1 < n) (hd : d ∈ band n) :
    form d n = 32 * log (ratio n d) ^ 5 / log n ^ 4 := by
  obtain ⟨h1,_,hr⟩ := in_band hd
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  have hv := log_nonneg hr
  have he : 1 - 2 * log d / log n = 2 * log (ratio n d) / log n := by
    rw [level hn h1]
    field_simp
  rw [form,cap,he,max_eq_right (by positivity)]
  field_simp
  ring

def billScale (C : ℝ) (n : ℕ) :=
  3932160 * C * √(n:ℝ) / (log n ^ 2 * √(log n))

lemma scale (hn : 1 < n) (hd : d ∈ band n) (hc : 0 ≤ C) :
    major C n d * form d n ≤ billScale C n * quarter (ratio n d)^3 := by
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  have hs := log_est (in_band hd).2.2
  have hq := q_nn (ratio n d)
  rw [form_eq hn hd]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤32))
      (by positivity : 0 ≤ log n ^ 4)) (by unfold major;positivity : 0 ≤ major C n d)).trans ?_
  apply le_of_eq
  rw [major,billScale]
  field_simp
  rw [sq_sqrt hp.le]
  ring

def asymPrice (C : ℝ) (n : ℕ) := C * n / (log n ^ 2 * √(log n))

theorem account (hn : 1 < n) (hc : 0 ≤ C) :
    ∑ d ∈ band n, major C n d * form d n ≤ asymPrice (15728640*C) n := by
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  have hb : 0 ≤ billScale C n := by unfold billScale; positivity
  refine (sum_le_sum (fun d h => scale hn h hc)).trans ?_
  rw [← mul_sum,band]
  refine (mul_le_mul_of_nonneg_left (parcel_sum (sqrt_nonneg _)) hb).trans (le_of_eq ?_)
  rw [billScale,asymPrice]
  linear_combination (15728640*C/(log n ^ 2 * √(log n))) *
    Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)

#print axioms form_eq
#print axioms scale
#print axioms account

end ZwsAudit.Quint
end
