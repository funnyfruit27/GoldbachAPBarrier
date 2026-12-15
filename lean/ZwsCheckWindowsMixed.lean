import ZwsCheckWindowsBoxes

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

def UniformAP (C : ℝ) : Prop :=
  0 < C ∧ ∀ {n a b : ℕ}, Frame n a b → GoodRows n a b (C * apErr n)

def apFee (n j : ℕ) (T C : ℝ) := closeCost n j T (perAP C n) +
  5 * n * (Zero.cap * (1+T)) * peak n T

lemma lines (h : Layout n F) (hc : UniformAP C) (ht : 0 ≤ T) :
    ∑ w ∈ F, |correction n w.1 w.2| ≤ apFee n F.card T C := by
  have h0 := hc.1
  have h1 : 0 ≤ log n := log_nn _
  calc
    _ ≤ ∑ w ∈ F, ∑ d ∈ band n, |lineError n w.1 w.2 d| := by
      refine sum_le_sum fun w _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)
    _ ≤ _ := by
      rw [sum_comm,split_band n ht,apFee]
      refine add_le_add (early_bound n F.card ht (by unfold perAP apErr;positivity) ?_) ?_
      · intro d hd
        refine (sum_le_sum (fun w hw =>
          rough_line (h.frame hw) h0.le (hc.2 (h.frame hw)) hd)).trans_eq ?_
        rw [sum_const,nsmul_eq_mul]
      refine (sum_le_sum (fun d hd => late_ap h ht hd)).trans ?_
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (phi_total n ht)
        (by positivity)) (by unfold peak; positivity)

lemma reverse_lines (h : Layout n F) (hc : UniformAP C) (ht : 0 ≤ T) :
    ∑ w ∈ F, |correction n (reverseCut n w.2) (reverseCut n w.1)| ≤ apFee n F.card T C := by
  have e := lines h.turn hc ht
  rw [sum_image h.inj,card_image_of_injOn h.inj] at e
  exact e

#print axioms lines
#print axioms reverse_lines

end ZwsAudit.Windows
end
