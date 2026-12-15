import ZwsCheckPrimeMarkSieve

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

theorem two_depth (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hx : z ≤ X)
    (hr : 0 < R) (hu : beyond z R) (hb : R*X^12 ≤ n)
    (_hc : 0 < C) (hm : log X ≤ C * log z * massAt z X)
    (hg : ∀ p ∈ U, Twins.both n z p)
    (hv : ∀ p ∈ U, R ∣ p ∧ beyond X p) :
    U.card * (R:ℝ) * log X * log z ≤ (16*C+10) * capacityAt n := by
  have hs := full_net (X:=X) hn ev hz hr hu hg
  rw [sum_congr rfl (g:=fun _ => massAt z X ^ 2)
    (fun p hp => congrArg (fun t : ℝ => t^2)
      (fixed_response hr (hv p hp).1 (hv p hp).2 z)),sum_const,nsmul_eq_mul,
    boundAt,exact_form hr] at hs
  have h1 := Real.log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
  have h2 := h1.trans_le (log_order hx)
  have h3 := mass_one z (show 1 ≤ X by omega)
  have h4 := capacity_nonneg hn ev
  have h5 : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have he : (R:ℝ)*z^4*X^6*log X*log z ≤ capacityAt n := by
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg z) (Nat.cast_le (α:=ℝ) |>.mpr hx) 4
    have h7 := Real.log_le_self (Nat.cast_nonneg X)
    have h8 := (log_order hx).trans h7
    have h9 : (R:ℝ)*X^12 ≤ n := by exact_mod_cast hb
    have hx1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6
      (Nat.cast_nonneg R)) (by positivity : (0:ℝ) ≤ X^6)
    exact (mul_le_mul (mul_le_mul hx1 h7 h2.le (by positivity)) h8 h1.le (by positivity)).trans
      ((le_of_eq (by ring : (R:ℝ)*X^4*X^6*X*X = R*X^12)).trans (h9.trans h5))
  have hx1 := mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ (R:ℝ) * log X * log z)
  have hx2 := mul_le_mul_of_nonneg_left hm (zero_le_one.trans (sigma_ge hn ev))
  have hx3 : 1 ≤ massAt z X ^ 2 := one_le_pow₀ h3
  have hx4 := mul_le_mul_of_nonneg_left hx3 h4
  have ha : (8 * sigma n * n / log z ^ 2 * (massAt z X / R)) *
      ((R:ℝ)*log X*log z) ≤ 8 * C * capacityAt n * massAt z X ^ 2 := by
    rw [capacityAt] at *
    field_simp
    linarith only [hx2]
  refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hx3)
  linarith only [hx1,ha,he,hx4]

#print axioms two_depth

end ZwsAudit.PrimeMark
end
