import ZwsCheckMirrorRationals
import ZwsCheckMirrorKernel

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

theorem compare_all (v : band n f) (hn : 1 ≤ n) (m₁ : 1 ≤ M) (g : 2*(M:ℝ)^2 ≤ n)
    (ht : 0≤t) (w : weightFit n M t) :
    ‖light n M f - (partialModel n M f:ℂ)‖ ≤ 14*(M:ℝ)^2 * variation n f ^2 * t := by
  let Q := (n:ℝ)/M
  have m₀ : (0:ℝ)<M := by exact_mod_cast m₁
  have n₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hQ : 0 < Q := div_pos n₀ m₀
  have p := (shape m₁ g).2
  have hI : majorArcDenoms (M:ℝ) = Icc 1 M := by simp [majorArcDenoms]
  rw [light,partialModel,majorArcIntegral_eq_sum_of_continuous (continuous_joined n f) p,
    hI,Complex.ofReal_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 M, 14 * M * variation n f ^2 * t := by
      refine sum_le_sum fun q hq => ?_
      have hq1 := (mem_Icc.mp hq).1
      have q₀ : (0:ℝ)<q := by exact_mod_cast hq1
      rw [Complex.ofReal_mul,← denominator hq1 n f hQ,←sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ coprimeResidues q, variation n f^2 * t * (7*n) * (2/(q*Q)) := by
          refine sum_le_sum fun a ha => ?_
          have hf : IntegrableOn (joined n f) (majorArc q a Q) :=
            (continuous_joined n f).continuousOn.integrableOn_Icc
          have hg : IntegrableOn (atom n q a f) (majorArc q a Q) :=
            (continuous_atom n q a f).continuousOn.integrableOn_Icc
          rw [←integral_sub hf hg]
          have hm : volume (majorArc q a Q) < ⊤ := by rw [volume_majorArc hq1 _ hQ];simp
          have hb := norm_setIntegral_le_of_norm_le_const hm
            (fun x hx => compare_one a x w v hn hq ha hx)
          simpa [Measure.real,volume_majorArc hq1 _ hQ,ENNReal.toReal_ofReal
            (by positivity : (0:ℝ) ≤ 2/(q*Q))] using hb
        _ = (q.totient:ℝ) * (variation n f^2 * t * (7*n) * (2/(q*Q))) := by
          simp [coprimeResidues,Nat.totient_eq_card_coprime,Nat.coprime_comm,nsmul_eq_mul]
        _ ≤ (q:ℝ) * (variation n f^2 * t * (7*n) * (2/(q*Q))) := by
          gcongr
          exact_mod_cast Nat.totient_le q
        _ = _ := by dsimp [Q];field_simp;ring
    _ = _ := by simp [nsmul_eq_mul];ring

#print axioms compare_all

end ZwsAudit.Mirror
end
