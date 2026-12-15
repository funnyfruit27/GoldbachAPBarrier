import ZwsCheckHingeAxer
import ZwsCheckHingeAquila
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import ZwsCheckPositiveRoot

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

open AnalyticNumberTheory.RiemannZeta

theorem aquila_constant (n : ℕ) : AquilaHinge.singular n = sigma n := by
  have hs : Function.mulSupport twin ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (by simp [twin,show ¬ p.Prime from hn])
  have eq : (∏' p : Nat.Primes, AquilaHinge.ordinaryMass p) = ∏' p : ℕ, twin p := by
    rw [← tprod_subtype_eq_of_mulSupport_subset hs]
    refine tprod_congr (fun p => ?_)
    simp [AquilaHinge.ordinaryMass,twin,p.2]
  rw [AquilaHinge.singular,eq,sigma]

theorem mertens_bound (g : Global) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ d ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius d : ℝ)| ≤ C*x^(1/2+ε) := by
  have hrh : RiemannHypothesisProp := by
    intro s hz h0 h1
    apply g 1 (1:DirichletCharacter ℂ 1) s h0 h1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  intro ε hε
  obtain ⟨C,hC,hM⟩ := mertensM_isBigO_of_riemannHypothesisProp hrh ε hε
  refine ⟨C,hC,fun x hx => ?_⟩
  simpa only [mertensM,Int.cast_sum] using hM x hx

theorem mertens_small (g : Global) :
    Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ)) / N)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hM⟩ := mertens_bound g (1/4) (by norm_num)
  have ht : Tendsto (fun N : ℕ => C * (N:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  apply squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have h := hM N hN'
  rw [Nat.floor_natCast] at h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hn,show -(1/4:ℝ) = (1/2+1/4)-1 by norm_num,
    Real.rpow_sub hn,Real.rpow_one,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hn.le

def average (n : ℕ) (x : ℝ) :=
  ∑ d ∈ (Icc 1 ⌊(n:ℝ)^x⌋₊).filter (fun d => d.Coprime n),
    mob d / (d.totient:ℝ) * (x * Real.log n - Real.log d)

theorem row_main (g : Global) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), 4 ≤ n → Even n → 1/100 ≤ x →
      x ≤ 4999/10000 → |average n x - sigma n| ≤ C * (n:ℝ)^(-x/2+ε) := by
  have hm := mertens_small g
  obtain ⟨C,hC,h⟩ := AquilaHinge.estimateFromBase (AquilaHinge.baseFromMertens
    (mertens_bound g) (GoldbachGrahamMoebius.hc_moebius_aux_axer hm)
    (GoldbachMoebiusLog.tendsto_logMoebiusSum_one hm)) ε hε
  refine ⟨C,hC,fun n x hn he hx hy => ?_⟩
  rw [← aquila_constant]
  exact h n x hn he hx hy

#print axioms row_main

end ZwsAudit.Hinge
end
