import ZwsCheckPrimeMarkToneMean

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

theorem tone_const (hk : 0 < K) (c : ℂ) (r x : ℕ) :
    toneSmooth K (fun _ => c) r x = c := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [toneSmooth,toneAvg,toneBlock]
    simp only [ih,sum_const,card_range,nsmul_eq_mul]
    have h0 : (K:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp

lemma tone_flat {z : ℂ} (h : z ^ K = 1) (hz : z ≠ 1) (x : ℕ) :
    toneBlock K (fun p => z^p) x = 0 := by
  have h1 : (∑ i ∈ range K, z^i) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hz)
    rw [geom_sum_mul,h,sub_self]
  simp only [toneBlock,pow_add,←mul_sum,h1,mul_zero]

theorem tone_vanish {z : ℂ} (h : z ^ K = 1) (hz : z ≠ 1) (hr : 0 < r) (x : ℕ) :
    toneSmooth K (fun p => z^p) r x = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    clear hr
    induction r generalizing x with
    | zero => rw [toneSmooth,toneSmooth,toneAvg,tone_flat h hz,zero_div]
    | succ r ih =>
      rw [toneSmooth,toneAvg,toneBlock]
      rw [sum_eq_zero (fun i _ => ih (x+i)),zero_div]

def slowCos (Q p : ℕ) := (slowRoot Q ^ p).re

lemma slowCos_bound (Q p : ℕ) : |slowCos Q p| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow,slow_norm,one_pow]

lemma slowCos_sq (Q p : ℕ) :
    slowCos Q p ^ 2 = (1+((slowRoot Q ^ 2) ^ p).re)/2 := by
  have hh : Complex.normSq (slowRoot Q ^ p) = 1 := by
    rw [Complex.normSq_eq_norm_sq,norm_pow,slow_norm,one_pow,one_pow]
  rw [Complex.normSq_apply] at hh
  rw [←pow_mul,mul_comm 2 p,pow_mul,sq (slowRoot Q ^ p),Complex.mul_re,slowCos]
  linarith

#print axioms tone_const
#print axioms tone_flat
#print axioms tone_vanish
#print axioms slowCos_bound
#print axioms slowCos_sq

end ZwsAudit.PrimeMark
end
