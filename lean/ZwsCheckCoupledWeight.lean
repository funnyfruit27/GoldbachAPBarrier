import ZwsCheckCoupledCRT

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma rising (he : 1 ≤ e) (hd : 1 ≤ d) (ha : a ≤ b) (hb : b ≤ n) :
    |∑ p ∈ Ioc a b, delta n e d p * form d p| ≤ 4 * form d n := by
  let W (i : ℕ) := max 0 (form d n - form d i)
  have ht : Antitone W :=
    fun _ _ hi => max_le_max le_rfl (sub_le_sub_left (form_mono d hi) _)
  have hn (i : ℕ) : 0 ≤ W i := le_max_left ..
  have hu (i : ℕ) : W i ≤ form d n := max_le (form_nn ..) (sub_le_self _ (form_nn ..))
  have h1 : |∑ p ∈ Ioc a b, delta n e d p * W p| ≤ 2 * W (a+1) :=
    Quint.abel ha ht hn (fun j h1 h2 => crt_count he hd h1 (h2.trans hb))
  have h2 : (∑ p ∈ Ioc a b, delta n e d p * form d p) =
      (∑ p ∈ Ioc a b, delta n e d p) * form d n -
      ∑ p ∈ Ioc a b, delta n e d p * W p := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hv := form_mono d ((mem_Ioc.mp hp).2.trans hb)
    rw [show W p = form d n - form d p from max_eq_right (sub_nonneg.mpr hv)]
    ring
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (form_nn d n)]
  have h3 := mul_le_mul_of_nonneg_right (crt_count he hd ha hb) (form_nn d n)
  linarith only [h1,h3,hu (a+1)]

def jointError (n a b e d : ℕ) :=
  ∑ p ∈ Ioc a b, delta n e d p * form d p * form e (n-p)

lemma weighted_crt (he : 1 ≤ e) (hd : 1 ≤ d) (ha : a ≤ b) (hb : b ≤ n) :
    |jointError n a b e d| ≤ 4 * form d n * form e n := by
  have h : Antitone (fun p => form e (n-p)) :=
    fun _ _ h' => form_mono _ (Nat.sub_le_sub_left h' _)
  have hv := Quint.abel (f:=fun p => delta n e d p * form d p) ha h
    (fun _ => form_nn ..) (C:=4 * form d n)
    (fun _ h1 h2 => rising he hd h1 (h2.trans hb))
  exact hv.trans (mul_le_mul_of_nonneg_left (form_mono e (Nat.sub_le ..))
    (mul_nonneg (by norm_num) (form_nn ..)))

#print axioms rising
#print axioms weighted_crt

end ZwsAudit.Coupled
end
