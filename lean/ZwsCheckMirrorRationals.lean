import ZwsCheckMirrorDual
import ZwsCheckMirrorSW

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Adapted from GoldbachBinaryMajorArcs, AnalyticNumberTheory by lixiang90,
via Goldbach-Proofs 49ca6da4d784375fd8d1b5425b01e4de4047b2f2.
Now applied to two reflected, complex-weighted profiles.
-/

def atom (n q : ℕ) (a : ℤ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  localModel n q a f α * localModel n q a (dual n f) α * e (-α*n)

theorem continuous_model (n q : ℕ) (a : ℤ) (f : ℕ → ℂ) :
    Continuous (localModel n q a f) :=
  continuous_const.mul ((continuous_wave n f).comp (continuous_id.sub continuous_const))

theorem continuous_atom (n q : ℕ) (a : ℤ) (f : ℕ → ℂ) :
    Continuous (atom n q a f) :=
  ((continuous_model n q a f).mul (continuous_model n q a (dual n f))).mul
    (continuous_e.comp (continuous_neg.mul continuous_const))

theorem single_arc (hq : 1 ≤ q) (a : ℤ) (n : ℕ) (f : ℕ → ℂ)
    {Q : ℝ} (hQ : 0 < Q) :
    ∫ α in majorArc q a Q, atom n q a f α =
      ((μ q:ℂ)/q.totient)^2 * e ((a:ℝ) * (-(n:ℝ)) / q) *
        (part n f (1 / (q*Q)):ℂ) := by
  rw [setIntegral_majorArc_eq _ hq a hQ,part_complex,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro β _
  simp only [atom,localModel,add_sub_cancel_left]
  rw [show -((a:ℝ)/q + β)*n = (a:ℝ) * (-(n:ℝ))/q + -β*n by ring,e_add]
  ring

theorem denominator (hq : 1≤q) (n : ℕ) (f : ℕ → ℂ)
    {Q : ℝ} (hQ : 0 < Q) :
    ∑ a ∈ coprimeResidues q, ∫ α in majorArc q a Q, atom n q a f α =
      (singularTermBinary q n:ℂ) * (part n f (1/(q*Q)):ℂ) := by
  simp_rw [single_arc hq _ n f hQ]
  rw [←sum_mul,←mul_sum]
  congr 1
  rw [div_pow,singularTermBinary]
  simp only [show q≠0 by omega,↓reduceIte]
  push_cast
  rw [←ramanujanSum_eq_ofReal_re hq,ramanujanSum]
  simp

theorem compare_one (a : ℕ) (x : ℝ) (w : weightFit n M t)
    (v : band n f) (hn : 1 ≤ n) (hq : q ∈ Icc 1 M) (ha : a ∈ coprimeResidues q)
    (hx : x ∈ majorArc q a ((n:ℝ)/M)) :
    ‖joined n f x - atom n q a f x‖ ≤ variation n f^2 * t * (7 * n) := by
  have hq₁ := (mem_Icc.mp hq).1
  have h₁ := w q hq a ha x hx f v
  have h₂ := w q hq a ha x hx _ (band_dual v)
  have h₃ := response_bound (vanishes (band_dual v) hn) x
  have h₄ := model_bound hq₁ a (vanishes v hn) x
  rw [dual_variation] at h₂ h₃
  unfold joined atom
  rw [←sub_mul,norm_mul,norm_e,mul_one,
    show ∀ a b c d : ℂ, a*b-c*d=(a-c)*b+c*(b-d) from fun _ _ _ _ => by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul h₁ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (mul_le_mul h₄ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₄))).trans_eq (by ring)

#print axioms denominator
#print axioms compare_one

end ZwsAudit.Mirror
end
