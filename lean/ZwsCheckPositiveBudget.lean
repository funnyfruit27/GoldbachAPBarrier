import ZwsCheckPositiveRows

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def cost (H K : ℝ) := 3*(H+2)+4 + 2*(2*(K+1)+3+cap)

structure Room (n a u D v : ℕ) : Prop where
  scale : Scale n u v v
  cutoff : 2 ≤ u
  large : 1 ≤ Real.log u
  order : u ≤ D
  fit : D*u ≤ a
  spend : (D:ℝ)*u*Real.log n^3*v ≤ Real.sqrt n

theorem Room.free (h : Room n a u D v) :
    (D:ℝ)*u*Real.log n * apErr n ≤ (n:ℝ)/v := by
  have hx := h.scale.pos
  have ht := (mul_le_mul_of_nonneg_left h.spend (Real.sqrt_nonneg n)).trans
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).le
  rw [apErr,le_div_iff₀ hx]
  linarith only [ht]

theorem Room.residual (h : Room n a u D v) (hw : Window n a b)
    (hr : GoodRows n a b (H * apErr n)) (hH : 0 ≤ H) (hF : ∀ d, |F d| ≤ 1) :
    |observed n a b (Zero.diff n (ramCut v)) (Balance.both u D F)| ≤
      (3*(H+2)+4) * ((n:ℝ)/v) := by
  have hy := zero_le_one.trans h.scale.vge
  have hl : 3 ≤ Real.log n := by linarith [hw.high]
  have hl' := Real.log_natCast_nonneg n
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 2) h.cutoff
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu'' : (u:ℝ)+2 ≤ 3*u := by linarith
  have hh : (3+Real.log n)*(1+Real.log n) ≤ 4 * Real.log n ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log n-3) hl']
  refine (diff_basic hw (good_diff h.scale.test hw hr h.scale.enough.1)
    (by unfold wide apErr; positivity) (by unfold narrow; positivity)
    hu h.order h.fit hF zero_le_one).trans ?_
  rw [one_mul,mul_add,add_mul (3*(H+2)) 4]
  refine add_le_add ?_ ?_
  · have h1 := mul_le_mul hu'' (h.scale.wide_est H)
      (by unfold wide apErr; positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.log n*D),
      mul_le_mul_of_nonneg_left h.free (by positivity : 0 ≤ 3*(H+2))]
  · linarith only [mul_le_mul_of_nonneg_right hh
      (by unfold narrow; positivity : 0 ≤ Real.log n * narrow n (ramCut v) v),h.scale.narrow_est]

theorem comparison (h : Room n a u D v) (hw : Window n a b)
    (hr : GoodRows n a b (H * apErr n)) (hH : 0 ≤ H) (hg : GoodTheta K) (hK : 0 ≤ K)
    (hF : ∀ d, |F d| ≤ 1) :
    |sumForm n a b u (profile D F)| ≤ cost H K * ((n:ℝ)/v) := by
  have hh := (total_rate hw h.scale.test h.scale.enough.1 h.scale.enough.2
    hg hK h.cutoff h.large hF D).trans (h.scale.typeII_est (by positivity))
  rw [cost,add_mul,add_comm]
  linarith only [h.residual hw hr hH hF,(abs_sub_abs_le_abs_sub _ _).trans hh]

#print axioms Room.free
#print axioms Room.residual
#print axioms comparison

end ZwsAudit.Positive
end
