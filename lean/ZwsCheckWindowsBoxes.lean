import ZwsCheckWindowsLate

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

lemma split_band (n : ℕ) (ht : 0 ≤ T) (f : ℕ → ℝ) :
    ∑ d ∈ band n, f d = ∑ d ∈ early n T, f d + ∑ d ∈ late n T, f d := by
  change _ = _ + ∑ d ∈ band n \ early n T, f d
  rw [sum_sdiff_eq_sub (early_sub n ht)]
  ring

lemma split_boxes (n : ℕ) (ht : 0 ≤ T) (f : ℕ → ℕ → ℝ) :
    ∑ e ∈ band n, ∑ d ∈ band n, f e d =
    (∑ e ∈ early n T, ∑ d ∈ band n, f e d) +
    (∑ d ∈ early n T, ∑ e ∈ late n T, f e d) +
    (∑ e ∈ late n T, ∑ d ∈ late n T, f e d) := by
  rw [split_band n ht,add_assoc]
  congr 1
  rw [sum_comm (s:=early n T),← sum_add_distrib]
  exact sum_congr rfl fun e _ => split_band n ht (f e)

def closeCost (n j : ℕ) (T : ℝ) (Y : ℝ) := √(n:ℝ) / exp T * (j * Y)

lemma early_bound (n j : ℕ) (ht : 0 ≤ T) {f : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ d ∈ band n, f d ≤ (j:ℝ) * C) :
    ∑ d ∈ early n T, f d ≤ closeCost n j T C := by
  refine (sum_le_sum (fun d hd => h d (early_sub n ht hd))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (size_early n T) (by positivity)

lemma early_rectangle (n j : ℕ) (ht : 0 ≤ T) (hu : U ⊆ band n)
    {f : ℕ → ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ e ∈ band n, ∀ d ∈ band n, f e d ≤ (j:ℝ) * C) :
    ∑ e ∈ early n T, ∑ d ∈ U, f e d ≤ closeCost n j T C * √(n:ℝ) := by
  have he := (Nat.cast_le.mpr (card_le_card hu)).trans (size_band n)
  refine (sum_le_sum (fun e he => sum_le_sum (fun d hd =>
    h e (early_sub n ht he) d (hu hd)))).trans ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  exact (mul_le_mul (size_early n T) (mul_le_mul_of_nonneg_right he (by positivity))
    (by positivity) (by positivity)).trans_eq (by unfold closeCost;ring)

#print axioms split_boxes
#print axioms early_bound
#print axioms early_rectangle

end ZwsAudit.Windows
end
