import ZwsCheckWindowsEarly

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

variable {F : Tiles}

def peak (n : ℕ) (T : ℝ) := 32 * T ^ 5 / log n ^ 4

lemma late_ap (h : Layout n F) (ht : 0 ≤ T) (hd : d ∈ late n T) :
    ∑ w ∈ F, |lineError n w.1 w.2 d| ≤
      5 * n * (d.totient:ℝ)⁻¹ * peak n T := by
  have hn : 1 < n := by have := h.large; omega
  calc
    _ ≤ ∑ w ∈ F, (∑ p ∈ Ioc w.1 w.2, |residual n d p|) * peak n T := by
      refine sum_le_sum fun w _ => ?_
      rw [sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
      rw [abs_mul,abs_of_nonneg (form_nn ..)]
      exact mul_le_mul_of_nonneg_left
        ((form_mono d (Nat.sub_le n p)).trans (late_form hn hd)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((h.pack fun p => abs_nonneg (residual n d p)).trans
        (ap_total h.all (late_sub n T hd))) (by unfold peak; positivity)

lemma late_crt (h : Layout n F) (he : e ∈ late n T) (hd : d ∈ late n T) :
    ∑ w ∈ F, |jointError n w.1 w.2 e d| ≤
      4 * n * (e.lcm d:ℝ)⁻¹ * (peak n T)^2 := by
  have hn : 1 < n := by have := h.large; omega
  have hg : 0 ≤ peak n T := (form_nn d n).trans (late_form hn hd)
  calc
    _ ≤ ∑ w ∈ F, (∑ p ∈ Ioc w.1 w.2, |Coupled.delta n e d p|) * (peak n T)^2 := by
      refine sum_le_sum fun w hw => ?_
      rw [sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
      rw [abs_mul,abs_mul,abs_of_nonneg (form_nn ..),abs_of_nonneg (form_nn ..),
        mul_assoc,pow_two]
      have hh := (mem_Ioc.mp hp).2.trans (h.frame hw).ab.2.2
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        ((form_mono d hh).trans (late_form hn hd))
        ((form_mono e (Nat.sub_le ..)).trans (late_form hn he)) (form_nn ..) hg) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((h.pack fun p => abs_nonneg (Coupled.delta n e d p)).trans
        (crt_total h.all (late_sub n T he) (late_sub n T hd))) (by positivity)

#print axioms late_ap
#print axioms late_crt

end ZwsAudit.Windows
end
