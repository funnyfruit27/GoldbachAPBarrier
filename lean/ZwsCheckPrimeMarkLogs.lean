import ZwsCheckPrimeMarkMeter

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

def tilted (n r : ℕ) := log n / (log n - log r)
def tiltMass (n : ℕ) (U : Finset ℕ) := ∑ r ∈ U, tilted n r / r
def rawRow (n i r : ℕ) := ∑ p ∈ crop n r (cut n i), log p ^ 2
def rowTheory (n i r : ℕ) := ∑ p ∈ crop n r (cut n i), semiWeight r p

lemma tilt_range (hl : 0 < log n) (hr : r^2 ≤ n) :
    1 ≤ tilted n r ∧ tilted n r ≤ 2 := by
  have ht := log_order hr
  dsimp only at ht
  rw [Nat.cast_pow,log_pow] at ht
  push_cast at ht
  have hh : 0 < log n - log r := by linarith only [ht,hl]
  rw [tilted,le_div_iff₀ hh,div_le_iff₀ hh]
  constructor <;> linarith only [ht,log_nn r]

lemma adjust_at (hl : 0 < log n) (hr : Nat.Prime r) (hb : 32*r^2 ≤ n)
    (hp : p ∈ crop n r z) :
    |log p^2 - tilted n r * log n * semiWeight r p| ≤ 4*log 4 * log n := by
  obtain ⟨hm,_,s,hs,_,rfl⟩ := crop_info hr hb hp
  have hr' := hr.pos
  have hs' := hs.pos
  have h1 : r^2 ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans hb
  obtain ⟨ha,hu⟩ := tilt_range hl h1
  have hx : r*s ≤ n ∧ n ≤ 4*(r*s) := by
    have ht := mem_Ioc.mp hm
    unfold start stop at ht
    omega
  have hd : log (r*s:ℕ) ≤ log n := log_order hx.1
  have he : log n ≤ log 4 + log (r*s:ℕ) := by
    have hw := Real.log_le_log (show 0 < (n:ℝ) by
      exact_mod_cast ((Nat.mul_pos hr.pos hs.pos).trans_le hx.1))
      (show (n:ℝ) ≤ 4*(r*s:ℕ) by exact_mod_cast hx.2)
    rw [Real.log_mul (by norm_num) (by positivity)] at hw
    exact hw
  have hf : tilted n r * (log n - log r) = log n := by
    have ht := log_order h1
    dsimp only at ht
    rw [Nat.cast_pow,Real.log_pow] at ht
    push_cast at ht
    exact div_mul_cancel₀ _ (show log n - log r ≠ 0 by linarith)
  have hw : semiWeight r (r*s) = log (r*s:ℕ) - log r := by
    rw [semiWeight,Nat.mul_div_cancel_left _ hr.pos,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring
  have ht : log (r*s:ℕ)^2 - tilted n r * log n * semiWeight r (r*s) =
      (log n - log (r*s:ℕ)) * (tilted n r * log n - log n - log (r*s:ℕ)) := by
    rw [hw]
    linear_combination -(log n)*hf
  rw [ht,abs_mul,abs_of_nonneg (sub_nonneg.mpr hd)]
  have hy := Real.log_natCast_nonneg (r*s)
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hv : |tilted n r * log n - log n - log (r*s:ℕ)| ≤ 2*log n := by
    rw [abs_le]
    constructor <;> linarith only [hd,hy,hl,mul_le_mul_of_nonneg_right ha hl.le,
      mul_le_mul_of_nonneg_right hu hl.le]
  exact (mul_le_mul (by linarith only [he] : log n-log (r*s:ℕ) ≤ log 4)
    hv (abs_nonneg _) h4).trans (by linarith only [mul_nonneg h4 hl.le])

#print axioms tilt_range
#print axioms adjust_at

end ZwsAudit.PrimeMark
end
