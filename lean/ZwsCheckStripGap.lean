import ZwsCheckStripAverage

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

theorem translate (hX : 0 < X) (hr : 0 < r) :
    |levelSum (X/r) - (levelSum X - log r)| ≤
      10 * ((r:ℝ)/X)^(1/4:ℝ) * reserve := by
  have hu : Icc 1 X ⊆ (X.factorial^2).divisors := by
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hn := Nat.factorial_pos X
    exact Nat.mem_divisors.mpr ⟨dvd_pow (Nat.dvd_factorial hd1 hd2) (by decide),by positivity⟩
  have hh := Nat.factorial_pos X
  have ha := evaluate hX hr hh hu
  have hb := evaluate hX (show 0 < 1 by decide) hh hu
  rw [Nat.div_one,Nat.cast_one,Real.log_one,sub_zero] at hb
  have hc : 10 * ((r:ℝ)/X)^(1/4:ℝ) * reserve ≥
      5 * ((r:ℝ)/X)^(1/4:ℝ) * reserve + 5 * (1/(X:ℝ))^(1/4:ℝ)*reserve := by
    have hd := Real.rpow_le_rpow (by positivity : 0 ≤ 1/(X:ℝ))
      (div_le_div_of_nonneg_right (by exact_mod_cast hr : (1:ℝ) ≤ r)
        (Nat.cast_nonneg X)) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith [mul_le_mul_of_nonneg_right hd reserve_pos.le]
  obtain ⟨hu,hv⟩ := abs_le.mp ha
  obtain ⟨hw,hz⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms translate

end ZwsAudit.Strip
end
