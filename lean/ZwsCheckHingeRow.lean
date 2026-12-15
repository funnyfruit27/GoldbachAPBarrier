import ZwsCheckHingeNormalization
import ZwsCheckHingeIntegral

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def coordinate (n d : ℕ) := Real.log d / Real.log n

def mark (n : ℕ) (f : ℝ → ℝ) (m : ℕ) :=
  ∑ d ∈ m.divisors, mob d * f (coordinate n d)

def score (n a b : ℕ) (f : ℝ → ℝ) :=
  Real.log n * response n a b (mark n f)

def coeff (n : ℕ) (x : ℝ) (d : ℕ) := mob d * (x * Real.log n - Real.log d)

def cutoff (n : ℕ) (x : ℝ) := Icc 1 ⌊(n:ℝ)^x⌋₊

theorem coordinate_nonneg (hn : 0 < Real.log n) (hd : 1 ≤ d) :
    0 ≤ coordinate n d :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) hn.le

theorem in_range (hn : 0 < Real.log n) (hd : 1 ≤ d) :
    d ∈ cutoff n x ↔ coordinate n d ≤ x := by
  have hn' : 0 < (n:ℝ) := by
    have : n ≠ 0 := by rintro rfl; simp at hn
    positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [coordinate,div_le_iff₀ hn,← Real.log_rpow hn',
    Real.log_le_log_iff hd' (by positivity),cutoff,mem_Icc,
    and_iff_right hd,Nat.le_floor_iff (by positivity)]

theorem short_mark (hn : 0 < Real.log n) (hm : 0 < m) (x : ℝ) :
    Real.log n * mark n (ramp x) m =
      ∑ d ∈ (cutoff n x).filter (fun d => d ∣ m), coeff n x d := by
  have hf : (cutoff n x).filter (fun d => d ∣ m) ⊆ m.divisors := by
    exact fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩
  rw [mark,mul_sum,← sum_subset hf]
  · refine sum_congr rfl (fun d hd => ?_)
    have h := (mem_filter.mp hd).1
    have h1 := (mem_Icc.mp h).1
    rw [ramp,max_eq_right (sub_nonneg.mpr ((in_range hn h1).mp h)),coeff,coordinate]
    field_simp
  intro d hd he
  have h1 := Nat.pos_of_mem_divisors hd
  have hh : x ≤ coordinate n d := le_of_not_ge fun h => he
    (mem_filter.mpr ⟨(in_range hn h1).mpr h,(Nat.mem_divisors.mp hd).1⟩)
  rw [ramp,max_eq_left (sub_nonpos.mpr hh),mul_zero,mul_zero]

theorem short_score (hw : Window n a b) (x : ℝ) :
    score n a b (ramp x) =
      ∑ d ∈ cutoff n x, coeff n x d * AP n (samples a b) logWeight d := by
  rw [score,Balance.response,mul_sum]
  simp_rw [AP,mul_sum,sum_filter]
  rw [sum_comm (s:=cutoff n x)]
  refine sum_congr rfl fun p hp => ?_
  have hl : 0 < Real.log n := by linarith [hw.high]
  rw [mul_left_comm,short_mark hl (gap_pos hw hp),sum_filter,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp [mul_comm]

theorem main_rewrite (n : ℕ) (x : ℝ) :
    average n x = ∑ d ∈ cutoff n x, coeff n x d * localMass n d := by
  rw [average,sum_filter,cutoff]
  refine sum_congr rfl fun d _ => ?_
  by_cases e : d.Coprime n
  · rw [localMass,ite_eq_left e.symm,ite_eq_left e,coeff,div_eq_mul_inv]
    ring
  rw [localMass,ite_eq_right (mt Nat.Coprime.symm e),ite_eq_right e,mul_zero]

#print axioms short_score
#print axioms main_rewrite

end ZwsAudit.Hinge
end
