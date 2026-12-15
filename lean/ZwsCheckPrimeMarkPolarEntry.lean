import ZwsCheckPrimeMarkPolarDual

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def polarFixed (n D E H F : ℕ) :=
  sigma n * ∑ p ∈ centralZone n, polarKernel n p D E * polarKernel n (n-p) H F

theorem polar_fixed (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E H F, polarRange n α D E → polarRange n α H F →
      |polarSep n D E H F - polarFixed n D E H F| ≤ ε * logUnit n A := by
  filter_upwards [polar_product_rate ha A he,eventually_ge_atTop 2] with n ht hn ev D E H F hd hf
  have hs := zero_le_one.trans (sigma_ge hn ev)
  have hl := log_nn n
  rw [polarSep,polarFixed,← mul_sub,abs_mul,abs_of_nonneg hs,← sum_sub_distrib]
  calc
    _ ≤ sigma n * ∑ _p ∈ centralZone n, ε / log n ^ A :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
        (sum_le_sum (ht D E H F hd hf))) hs
    _ ≤ sigma n * ((n:ℝ) * (ε / log n ^ A)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zone_card n)) (by positivity)) hs
    _ = _ := by rw [logUnit,capacityAt];ring

theorem polar_bill_model (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E H F, polarRange n α D E → polarRange n α H F →
      |polarBill n D E H F - polarFixed n D E H F| ≤ ε * logUnit n A := by
  filter_upwards [polar_separated ha A (half_pos he),polar_fixed ha A (half_pos he),
    eventually_ge_atTop 2] with n ht hu hn ev D E H F hd hf
  exact (abs_sub_le _ (polarSep n D E H F) _).trans ((add_le_add
    ((ht ev D E H F hd hf).trans (mul_le_mul_of_nonneg_left (pay_log hn ev A) (half_pos he).le))
    (hu ev D E H F hd hf)).trans_eq (by ring))

lemma polarGram_comm (n D E p : ℕ) : polarGram n D E p = polarGram n E D p := by
  rw [polarGram,polarGram]
  have hw (v : ℕ) : (roughForm n D p).within (D*gateCut n + v) :=
    fun _ h => (rough_within n D p _ h).trans (Nat.le_add_right ..)
  have hv : (roughForm n E p).within (D*gateCut n + E*gateCut n) :=
    fun _ h => (rough_within n E p _ h).trans (Nat.le_add_left ..)
  rw [DivForm.diagonal (hw (E*gateCut n)),DivForm.diagonal hv,DivForm.biprod,DivForm.biprod]
  exact sum_congr rfl fun _ _ => by ring

lemma polarKernel_comm (n p D E : ℕ) : polarKernel n p D E = polarKernel n p E D := by
  rw [polarKernel,polarKernel,polarGram_comm]

lemma polar_order {f : ℕ → ℕ → ℝ} (hf : ∀ d e, f d e = f e d) (d e : ℕ) :
    f (max d e) (min d e) = f d e := by
  rcases le_total d e with h|h
  · rw [max_eq_right h,min_eq_left h,hf]
  rw [max_eq_left h,min_eq_right h]

lemma polar_sorted (hd : D ∈ Icc 1 (powerAt n α)) (he : E ∈ Icc 1 (powerAt n α)) :
    polarRange n α (max D E) (min D E) := by
  rw [mem_Icc] at hd he
  rw [polarRange,mem_Icc,mem_Icc]
  omega

theorem polar_entry (g : Global) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ E ∈ Icc 1 (powerAt n α),
      ∀ H ∈ Icc 1 (powerAt n α), ∀ F ∈ Icc 1 (powerAt n α),
        |polarBase n D E H F - (polarFixed n D E H F - capacityAt n/4 + n*centralMass n)| ≤
          ε * logUnit n A := by
  filter_upwards [polar_rate g ha A (half_pos he),polar_bill_model ha A (half_pos he)]
    with n ht hu ev D hd E he' H hh F hf
  have h1 := polar_sorted hd he'
  have h2 := polar_sorted hh hf
  have hx := abs_le.mp (ht ev _ _ _ _ h1 h2)
  have hy := abs_le.mp (hu ev _ _ _ _ h1 h2)
  have hv : polarBase n (max D E) (min D E) (max H F) (min H F) = polarBase n D E H F := by
    unfold polarBase
    have hm (d e : ℕ) : polarX n (max d e) (min d e) = polarX n d e := by
      rcases le_total d e with h|h
      · rw [max_eq_right h,min_eq_left h,polar_symm]
      rw [max_eq_left h,min_eq_right h]
    rw [hm,hm]
  have hw : polarFixed n (max D E) (min D E) (max H F) (min H F) = polarFixed n D E H F := by
    unfold polarFixed
    congr 1
    exact sum_congr rfl fun p _ => by
      rw [polar_order (polarKernel_comm n p),polar_order (polarKernel_comm n (n-p))]
  rw [hv] at hx
  rw [hw] at hy
  rw [abs_le]
  constructor <;> linarith only [hx,hy]

#print axioms polar_fixed
#print axioms polar_bill_model
#print axioms polarGram_comm
#print axioms polarKernel_comm
#print axioms polar_order
#print axioms polar_sorted
#print axioms polar_entry

end ZwsAudit.PrimeMark
end
