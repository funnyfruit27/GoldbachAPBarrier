import ZwsCheckStripIndex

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

lemma level_eq (hU : Icc 1 X ⊆ U) : levelSum X =
    ∑ d ∈ U, signedC d * (harmonic (X/d):ℝ) := by
  refine Eq.trans ?_ ((staircase hU (fun d j => signedC d * (j:ℝ)⁻¹)).trans ?_)
  · refine sum_congr rfl fun q hq => ?_
    have hp : 0 < q := (mem_Icc.mp hq).1
    calc
      _ = (∑ d ∈ q.divisors, diffC d) / q := by
        rw [expand]
        field_simp
      _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun d hd => ?_
        rw [signedC,← div_eq_mul_inv,← div_mul_eq_div_div,← Nat.cast_mul,
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  · refine sum_congr rfl fun d _ => ?_
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]

def constantAt (m : ℕ) :=
  ∑ d ∈ (m^2).divisors, signedC d * (eulerMascheroniConstant - log d)

lemma bound_constant (m : ℕ) : |constantAt m| ≤ 5*reserve := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (majorant (m^2)) (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := Nat.pos_of_mem_divisors hd
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have ht := Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/4)
  have hb : |eulerMascheroniConstant-log d| ≤ 5*(d:ℝ)^(1/4:ℝ) := by
    have hs := Real.log_nonneg hh
    have h0 := Real.log_le_rpow_div (by positivity : 0 ≤ (d:ℝ)) (by norm_num : (0:ℝ)<1/4)
    have h1 := Real.one_half_lt_eulerMascheroniConstant
    have h2 := Real.eulerMascheroniConstant_lt_two_thirds
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,← major_scale hd1,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

#print axioms level_eq
#print axioms bound_constant

end ZwsAudit.Strip
end
