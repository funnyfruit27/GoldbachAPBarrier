import ZwsCheckPivotMix

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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

lemma both_lcm (hd : beyond z d) (he : beyond z e) : beyond z (d.lcm e) := by
  intro p hp hv
  have hh : d.lcm e ∣ d*e := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  exact (hp.dvd_mul.mp (dvd_trans hv hh)).elim (hd p hp) (he p hp)

lemma one_remainder (hq : Q ≤ n) (hd : d ∈ Icc 1 Q) (he : e ∈ Icc 1 Q)
    (hu : u ∈ tests z) (hv : v ∈ tests z) (b : Bool) (h c : ℕ) :
    |coefAt z b d * coefAt z b e * (lineSieve h (d.lcm e) c z).rem (u.lcm v)| ≤
      gainAt n b ^ 2 * (5*(z:ℝ)^2) := by
  have hn : 0 ≤ gainAt n b ^ 2 * (5*(z:ℝ)^2) := by positivity
  by_cases ht : coefAt z b d = 0
  · rw [ht,zero_mul,zero_mul,abs_zero]
    exact hn
  by_cases hm : coefAt z b e = 0
  · rw [hm,mul_zero,zero_mul,abs_zero]
    exact hn
  have hp := Nat.lcm_pos (show 0 < d from (mem_Icc.mp hd).1) (mem_Icc.mp he).1
  have hs := both_lcm (coef_pos b ht).2 (coef_pos b hm).2
  rw [abs_mul,abs_mul,sq (gainAt n b)]
  exact mul_le_mul (mul_le_mul (coef_le z b ((mem_Icc.mp hd).2.trans hq))
    (coef_le z b ((mem_Icc.mp he).2.trans hq)) (abs_nonneg _) (gain_nn _ _))
    (single_charge hp hs hu hv h c) (abs_nonneg _) (mul_self_nonneg _)

#print axioms both_lcm
#print axioms one_remainder

end ZwsAudit.Pivot
end
