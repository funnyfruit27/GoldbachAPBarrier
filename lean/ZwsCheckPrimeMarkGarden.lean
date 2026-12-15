import ZwsCheckPrimeMarkWeather
import ZwsCheckProductBoxBand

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

def growers (n : ℕ) := ProductBox.sliceAt (cut n 6) 18

lemma zsmall (hi : 14 ≤ i) (hz : 2 ≤ cut n i) : cut n i ^ 130 ≤ cut n 6 := by
  have ha : (cut n i ^ 130)^(2^6) ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (show 0 < cut n i by omega)
      (le_trans (by decide : 130*2^6 ≤ (2:ℕ)^14)
        (Nat.pow_le_pow_right (by decide) hi))).trans (brackets n i).1
  by_contra! h
  exact (brackets n 6).2.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt h) _).trans ha)

lemma small_standard (hy : 65536 ≤ cut n 6) :
    standard n ≤ cut n 6 ^ 17 := by
  let y := cut n 6
  have ha : standard n < (y+1)^16 := by
    by_contra! h
    have ht : ((y+1)^16)^(2^2) ≤ n := by
      rw [std_cut] at h
      exact (Nat.pow_le_pow_left h _).trans (brackets n 2).1
    rw [← pow_mul] at ht
    exact (brackets n 6).2.not_ge ht
  refine ha.le.trans ?_
  have h : 1 ≤ y := le_trans (by decide) hy
  calc
    _ ≤ (2*y)^16 := Nat.pow_le_pow_left (by omega) _
    _ = 2^16*y^16 := mul_pow _ _ _
    _ ≤ y*y^16 := Nat.mul_le_mul_right _ hy
    _ = y^17 := (pow_succ' y 16).symm

lemma grower_scale (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hr : r ∈ growers n) :
    Nat.Prime r ∧ cut n 6 < r ∧ standard n * cut n j < r ∧
      r ≤ cut n 6 ^ 19 ∧ 32*r^2 ≤ n := by
  let y := cut n 6
  obtain ⟨hp,hb,hu⟩ := ProductBox.in_slice.mp hr
  have hh : 32 ≤ y := le_trans (by decide) hy
  have h : 0 < y := by omega
  refine ⟨hp,lt_of_le_of_lt ?_ hb,lt_of_le_of_lt ?_ hb,hu,?_⟩
  · exact Nat.le_self_pow (by decide) y
  · exact (Nat.mul_le_mul (small_standard hy) (cut_dec n hj)).trans_eq (pow_succ y 17).symm
  calc
    _ ≤ y*(y^19)^2 := Nat.mul_le_mul hh (Nat.pow_le_pow_left hu _)
    _ = y^39 := by rw [← pow_mul,← pow_succ']
    _ ≤ y^(2^6) := Nat.pow_le_pow_right h (by decide)
    _ ≤ n := (brackets n 6).1

lemma grower_harmonic : ∀ᶠ n : ℕ in atTop, (1:ℝ)/38 ≤ ∑ r ∈ growers n, (r:ℝ)⁻¹ := by
  filter_upwards [cut_ge_nat 6 10,cut_large 6 0 (exp (4*Abel.toll))] with n hy he
  rw [pow_zero,mul_one] at he
  have ht := Real.log_le_log (exp_pos _) he
  rw [Real.log_exp] at ht
  exact le_trans (le_of_eq (by norm_num)) (ProductBox.prime_mass hy ht 18)

#print axioms zsmall
#print axioms small_standard
#print axioms grower_scale
#print axioms grower_harmonic

end ZwsAudit.PrimeMark
end
