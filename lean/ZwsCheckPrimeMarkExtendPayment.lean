import ZwsCheckPrimeMarkExtendGross
import ZwsCheckPrimeMarkExtendScale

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

lemma small_tail (he : Economy n K C) (hn : 1 ≤ n) (hd : D ≤ n) (hv : E ≤ n) :
    (K:ℝ)^3 * (amplify n * totalSpill n K D E (K^6)) ≤ n := by
  have h1 : (K:ℝ)^6 * totalSpill n K D E (K^6) ≤ 16 * (K:ℝ)^2 * envelope n ^ 2 := by
    rw [← Nat.cast_pow]
    exact spill_total hn hd hv (K^6) K
  have := env_nn n
  have := log_nn n
  have ha : 0 ≤ amplify n := by unfold amplify toll;positivity
  have hb := he.1
  have hk : 0 < (K:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos hk 3)
  have hg := mul_le_mul_of_nonneg_left h1 ha
  have ht := mul_le_mul_of_nonneg_left he.2.2.1 (by positivity : (0:ℝ) ≤ K^2*n)
  unfold amplify toll at hg ⊢
  linarith only [hg,ht]

lemma small_cross (he : Economy n K C) (hd : D*K^4 ≤ standard n) (hv : E ≤ standard n^2) :
    (K:ℝ)^3 * (D * (E:ℝ) * Marked.jointCost n (standard n)) ≤ n := by
  have hd' : (D:ℝ)*K^4 ≤ standard n := by exact_mod_cast hd
  have hv' : (E:ℝ) ≤ (standard n:ℝ)^2 := by exact_mod_cast hv
  calc
    _ ≤ (K:ℝ)^3 * (D * (E:ℝ) * (K * (standard n:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (small_bill he _) (by positivity)) (by positivity)
    _ = ((D:ℝ)*K^4) * (standard n:ℝ) * E := by ring
    _ ≤ (standard n:ℝ)^2 * (standard n:ℝ)^2 := by
      exact mul_le_mul ((mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)).trans_eq
        (sq _).symm) hv' (Nat.cast_nonneg _) (sq_nonneg _)
    _ ≤ √(n:ℝ) * √(n:ℝ) :=
      mul_le_mul (standard_sq_le _) (standard_sq_le _) (by positivity) (by positivity)
    _ = n := Real.mul_self_sqrt (by positivity)

lemma small_axis (he : Economy n K C) (hv : E*K^4 ≤ standard n^2) :
    (K:ℝ)^3 * (E * axisPrice n C) ≤ n := by
  have hv' : (E:ℝ)*K^4 ≤ (standard n:ℝ)^2 := by exact_mod_cast hv
  calc
    _ ≤ (K:ℝ)^3 * (E * ((K:ℝ) * √(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (small_ap he) (by positivity)) (by positivity)
    _ = (E:ℝ)*K^4 * √(n:ℝ) := by ring
    _ ≤ √(n:ℝ) * √(n:ℝ) :=
      mul_le_mul_of_nonneg_right (hv'.trans (standard_sq_le _)) (by positivity)
    _ = n := Real.mul_self_sqrt (by positivity)

lemma gross_payment (h : Ready n (standard n) C T) (he : Economy n K C)
    (hd : D*K^4 ≤ standard n) (hv : E*K^4 ≤ standard n^2) :
    (K:ℝ)^2 * gross n (standard n) K D E (K^6) C ≤ 8 * (n:ℝ) / K := by
  have hk := he.1
  have hx := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)).trans hd
  have hy := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)).trans hv
  have hw := (standard_sq_small h).trans (((full n).frame h.big h.high).sorted.trans
    ((full n).frame h.big h.high).ab.2.2)
  have h0 := mul_le_mul_of_nonneg_left (area_cost n (standard n) K D E (K^6) he.2.1)
    (by positivity : (0:ℝ) ≤ K^3)
  rw [le_div_iff₀ (by positivity : 0 < (K:ℝ))]
  linarith only [h0,small_tail he h.pos (hx.trans h.Qle) (hy.trans hw),
    small_cross he hd hy,small_axis he hv,Nat.cast_nonneg (α:=ℝ) n]

#print axioms small_tail
#print axioms small_cross
#print axioms small_axis
#print axioms gross_payment

end ZwsAudit.PrimeMark
end
