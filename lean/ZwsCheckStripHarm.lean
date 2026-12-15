import ZwsCheckStripBound

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma harmonic_gap {x : ℝ} (hx : 0 < x) (ha : (a:ℝ) ≤ x) (hb : x < (a:ℝ)+1) :
    |(harmonic a : ℝ) - (log x + eulerMascheroniConstant)| ≤ 5 * (1/x)^(1/4:ℝ) := by
  rcases Nat.eq_zero_or_pos a with h|h
  · subst a
    simp only [Nat.cast_zero, zero_add] at hb
    have hi : (1:ℝ) ≤ 1/x := (one_le_div hx).mpr hb.le
    have hr := Real.one_le_rpow hi (by norm_num : (0:ℝ) ≤ 1/4)
    have hc := Real.log_le_rpow_div (by positivity : 0 ≤ 1/x) (by norm_num : (0:ℝ) < 1/4)
    rw [one_div,Real.log_inv] at hc
    simp only [harmonic_zero,Rat.cast_zero]
    have hx1 := Real.log_nonpos hx.le hb.le
    have h1 := Real.one_half_lt_eulerMascheroniConstant
    have h2 := Real.eulerMascheroniConstant_lt_two_thirds
    rw [one_div] at hr ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast h
  have h2 : 0 < (a:ℝ) := by linarith
  have xl := Real.log_le_log h2 ha
  have xh := Real.log_le_log hx hb.le
  have el := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant a
  rw [Real.eulerMascheroniSeq] at el
  have eh := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' a
  rw [Real.eulerMascheroniSeq',ite_eq_right h.ne'] at eh
  have gap : log ((a:ℝ)+1) - log a ≤ 1/(a:ℝ) := by
    rw [← Real.log_div (by positivity) h2.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  have h3 : 1/(a:ℝ) ≤ 2*(1/x) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ h2 hx]
    linarith
  have hx1 : 1/x ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
  have h4 : 1/x ≤ (1/x)^(1/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1/x) hx1
      (by norm_num : (1/4:ℝ) ≤ 1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms harmonic_gap

end ZwsAudit.Strip
end
