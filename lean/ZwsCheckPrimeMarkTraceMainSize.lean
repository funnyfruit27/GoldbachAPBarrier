import ZwsCheckPrimeMarkTraceSize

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

theorem trace_main_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ D, BalancedCut n D →
      |truncSigma n D| ≤ C*rootLog n := by
  obtain ⟨c,hc,hh⟩ := Deletion.sigma_bound
  obtain ⟨K,hK,hb⟩ := Tune.series_bound (by norm_num : (0:ℝ)<1/4)
  refine ⟨K + 2/c,by positivity,?_⟩
  filter_upwards [hh] with n hs ev D hd
  have hf := hd.frame
  have hn : 1 ≤ n := by have := hf.large;omega
  have hu := hd.small.2.trans (hf.sorted.trans hf.ab.2.2)
  have hp := hd.pos
  have h1 : |truncSigma n D - sigma n| ≤ K := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<D)
    exact (hb hn ev hp hu).trans (mul_le_mul_of_nonneg_left hd.big hK.le)
  have h2 : sigma n ≤ 2/c * rootLog n := by
    have hl := Real.log_le_rpow_div (by linarith only [hf.high] : 0 ≤ log n)
      (by norm_num : (0:ℝ)<1/2)
    rw [←Real.sqrt_eq_rpow] at hl
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,rootLog]
    linarith only [hs ev,hl]
  have h3 := le_mul_of_one_le_right hK.le
    (rootLog_one (by linarith only [hf.high] : 1 ≤ log n))
  have hs0 := Zero.sigma_ge (by have := hf.large;omega) ev
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,h2,hs0,h3],
    by linarith only [(abs_le.mp h1).2,h2,h3]⟩

theorem trace_mixed (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ D, BalancedCut n D →
      |reflectedValue n (factor D)| ≤ C*((n:ℝ)*rootLog n) := by
  obtain ⟨A,hA,hb⟩ := trace_main_bound
  obtain ⟨k,hk,hr⟩ := Coupled.aprime g
  refine ⟨A + 16*k,by positivity,?_⟩
  filter_upwards [hb] with n hh ev D hd
  have hf := hd.frame
  have hn : 1 ≤ n := by have := hf.large;omega
  have he : |((central n).card:ℝ) * truncSigma n D| ≤ A*((n:ℝ)*rootLog n) := by
    rw [abs_mul,Nat.abs_cast]
    refine (mul_le_mul (Nat.cast_le.mpr (strip_card hn)) (hh ev D hd) (abs_nonneg _)
      (Nat.cast_nonneg _)).trans_eq ?_
    ring
  have hx := cross_bound hf (by unfold apErr;positivity) (hr hf) hd.small.2
  have hu := mul_le_mul_of_nonneg_left hd.cross_scale hk.le
  rw [abs_le] at he hx ⊢
  constructor <;> linarith only [he,hx,hu]

#print axioms trace_main_bound
#print axioms trace_mixed

end ZwsAudit.PrimeMark
end
