import ZwsCheckMirrorAbel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem dual_wave (n : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    wave n (dual n f) x * e (-x*n) = conj (wave n f x) := by
  unfold wave expSum
  rw [sum_mul,map_sum]
  have w {i : ℕ} (h : i ∈ row n) : n-(n-i)=i := by
    have := mem_Icc.mp h
    omega
  refine sum_nbij' (n-·) (n-·) (fun _ h => row_flip h) (fun _ h => row_flip h)
    (fun _ h => w h) (fun _ h => w h) ?_
  intro i hi
  have u := mem_Icc.mp hi
  have s : i ≤ n := by omega
  rw [map_mul,dual,mul_assoc,← e_add,← Complex.star_def,star_e,Nat.cast_sub s]
  congr 2
  ring

theorem mod_square (n : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    wave n f x * wave n (dual n f) x * e (-x*n) = ((‖wave n f x‖^2:ℝ):ℂ) := by
  rw [mul_assoc,dual_wave,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def part (n : ℕ) (f : ℕ → ℂ) (H : ℝ) : ℝ :=
  ∫ x in (-H)..H, ‖wave n f x‖^2

theorem part_complex (n : ℕ) (f : ℕ → ℂ) (H : ℝ) :
    (part n f H:ℂ) = ∫ x in (-H)..H, wave n f x * wave n (dual n f) x * e (-x*n) := by
  simp_rw [mod_square]
  exact (Complex.ofRealCLM.intervalIntegral_comp_comm
    (((continuous_wave n f).norm.pow 2).intervalIntegrable (-H) H)).symm

theorem part_half (n : ℕ) (f : ℕ → ℂ) : part n f (1/2) = power n f := by
  have g := integral_norm_sq_expSum_shift f (row n) (-(1/2))
  rw [show -(1/2:ℝ)+1=1/2 by norm_num] at g
  exact g

theorem part_bounds (n : ℕ) (f : ℕ → ℂ) (u : 0 ≤ H) (v : H ≤ 1/2) :
    0 ≤ part n f H ∧ part n f H ≤ power n f := by
  rw [←part_half]
  unfold part
  refine ⟨intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _),?_⟩
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) v
    (Eventually.of_forall fun x => sq_nonneg _)
    (((continuous_wave n f).norm.pow 2).intervalIntegrable _ _)

#print axioms dual_wave
#print axioms part_complex
#print axioms part_bounds

end ZwsAudit.Mirror
end
