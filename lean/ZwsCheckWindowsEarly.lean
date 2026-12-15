import ZwsCheckWindowsCRT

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

def perAP (C : ℝ) (n : ℕ) := C * apErr n * log n
def perCRT (n : ℕ) := 4 * log n * log n

lemma form_log (d n : ℕ) : form d n ≤ log n := by
  have ht : Quint.cap d n ≤ 1 :=
    max_le (by norm_num) (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (log_nn _)) (log_nn _)))
  exact mul_le_of_le_one_right (log_nn _)
    (pow_le_one₀ (le_max_left ..) ht)

lemma rough_line (hw : Frame n a b) (hc : 0 ≤ C) (hr : GoodRows n a b (C * apErr n))
    (hd : d ∈ band n) : |lineError n a b d| ≤ perAP C n := by
  have hm : Antitone (fun p : ℕ => form d (n-p)) :=
    fun _ _ h' => form_mono _ (Nat.sub_le_sub_left h' _)
  refine (Quint.abel (f:=residual n d) (C:=C * apErr n) hw.sorted hm (fun _ => form_nn _ _)
    (fun j h₁ h₂ => ?_)).trans ?_
  · rw [first_rows h₁]
    exact hr _ h₁ h₂ d (in_band hd).1 (band_le hw hd)
  exact mul_le_mul_of_nonneg_left ((form_mono _ (Nat.sub_le ..)).trans (form_log d n))
    (by unfold apErr; positivity)

lemma rough_crt (hw : Frame n a b) (he : e ∈ band n) (hd : d ∈ band n) :
    |jointError n a b e d| ≤ perCRT n := by
  refine (weighted_crt (in_band he).1 (in_band hd).1 hw.sorted hw.ab.2.2).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (form_log d n) (by norm_num))
    (form_log e n) (form_nn _ _) (mul_nonneg (by norm_num) (log_nn _))

#print axioms form_log
#print axioms rough_line
#print axioms rough_crt

end ZwsAudit.Windows
end
