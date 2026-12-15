import ZwsCheckGridBins

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {D₀ : ℝ}

theorem exp_small (hh : x ≤ 1/2) : Real.exp x ≤ 2 :=
  (Real.exp_le_exp.mpr (hh.trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2))).trans_eq
    (Real.exp_log (by norm_num))

theorem guard (hd : 2 ≤ D₀) (hp : 2 ≤ p) (hx : 1 ≤ x) (hs : 4*x ≤ p) :
    x ≤ (edge D₀ (slot D₀ p - 1):ℝ) := by
  have hd' : 0 < D₀ := by linarith
  have hv : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hh := slot_pos hd' hp
  have hh' : Real.log p ≤ (↑(slot D₀ p - 1):ℝ) / D₀ + 1/D₀ := by
    rw [← add_div,le_div_iff₀ hd',Nat.cast_sub hh,Nat.cast_one,sub_add_cancel,mul_comm]
    exact Nat.le_ceil _
  have h1 := Real.exp_le_exp.mpr hh'
  rw [Real.exp_log hv,Real.exp_add] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (exp_small ((div_le_iff₀ hd').mpr (by linarith))) (Real.exp_pos _).le)
  unfold edge
  linarith only [hx,hs,h2,Nat.lt_floor_add_one (Real.exp ((↑(slot D₀ p - 1):ℝ)/D₀))]

theorem logs_close (h : 1 ≤ x) (hd : 2*x^2 ≤ D₀) (hq : 2 ≤ q)
    (he : slot D₀ p = slot D₀ q) :
    Real.log p ≤ (1+1/x^2) * Real.log q := by
  have hx : 0 < x := by linarith
  have hh : 0 < D₀ := by nlinarith
  have hl : 1/2 ≤ Real.log q :=
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  have hc : 1/D₀ ≤ 1/x^2 * Real.log q := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hh (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hl hh.le,hd]
  linarith only [hc,slot_close hh he]

#print axioms guard
#print axioms logs_close

end ZwsAudit.Grid
end
