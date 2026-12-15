import ZwsCheckPrimeMarkTriad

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

namespace Triad
variable (htd : Triad Q p r s t)
include htd

theorem reading :
    plain Q p =
      -2*log p + log r + log s + log t +
      (if r*s ≤ Q then log p - log r - log s else 0) +
      (if r*t ≤ Q then log p - log r - log t else 0) +
      (if s*t ≤ Q then log p - log s - log t else 0) -
      (if r*s*t ≤ Q then log p - log r - log s - log t else 0) := by
  have hrs := (Nat.coprime_primes htd.first htd.second).mpr htd.lt.ne
  have hst := (Nat.coprime_primes htd.second htd.third).mpr htd.gt.ne
  have hrt := (Nat.coprime_primes htd.first htd.third).mpr (htd.lt.trans htd.gt).ne
  have ht := htd.small
  have hs := htd.gt.le.trans ht
  have hr := htd.lt.le.trans hs
  have h1 := htd.first.one_lt.le.trans hr
  have h2 := htd.first.pos
  have h3 := htd.second.pos
  have h4 := htd.third.pos
  unfold plain
  rw [htd.eight _ (by
    intro d _ hd
    by_contra! hh
    exact hd (by rw [ite_eq_right hh.not_ge,mul_zero]))]
  simp only [ite_eq_left ht,ite_eq_left hs,ite_eq_left hr,ite_eq_left h1,
    show mob 1 = 1 by simp [mob],
    Zero.mob_mul (Nat.coprime_mul_iff_left.mpr ⟨hrt,hst⟩),Zero.mob_mul hrs,
    Zero.mob_mul hst,Zero.mob_mul hrt,Zero.mobp htd.first,Zero.mobp htd.second,
    Zero.mobp htd.third,Nat.cast_one,log_one,Nat.cast_mul,log_mul (by positivity : (r:ℝ) ≠ 0)
      (by positivity : (s:ℝ) ≠ 0),log_mul (by positivity : (r:ℝ) ≠ 0)
      (by positivity : (t:ℝ) ≠ 0),log_mul (by positivity : (s:ℝ) ≠ 0)
      (by positivity : (t:ℝ) ≠ 0),log_mul (by positivity : (r:ℝ)*s ≠ 0)
      (by positivity : (t:ℝ) ≠ 0),← sub_sub]
  ring

theorem sign_cases :
    (s*t ≤ Q → 0 ≤ plain Q p) ∧
    (0 < plain Q p → s*t ≤ Q ∧ Q < r*s*t ∧ plain Q p ≤ log p) := by
  have hr := htd.first.pos
  have hs := htd.second.pos
  have ht := htd.third.pos
  have ha : r*s ≤ r*t := Nat.mul_le_mul_left _ htd.gt.le
  have hb : r*t ≤ s*t := Nat.mul_le_mul_right _ htd.lt.le
  have hc : s*t ≤ r*s*t := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hr)
  have hd : log (r*s*t:ℕ) ≤ log p := log_order (Nat.le_of_dvd htd.pos htd.divisor)
  simp only [Nat.cast_mul,log_mul (by positivity : (r:ℝ) ≠ 0)
    (by positivity : (s:ℝ) ≠ 0),log_mul (by positivity : (r:ℝ)*s ≠ 0)
    (by positivity : (t:ℝ) ≠ 0)] at hd
  have hr1 := log_nn r
  have hs1 := log_nn s
  have ht1 := log_nn t
  rw [htd.reading]
  split_ifs <;> first | omega | (constructor <;> intro <;>
    first | omega | linarith | (refine ⟨by omega,by omega,?_⟩; linarith))

end Triad

#print axioms Triad.reading
#print axioms Triad.sign_cases

end ZwsAudit.PrimeMark
end
