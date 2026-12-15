import ZwsCheckBoxTwist
import ZwsCheckBalancePowers

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

open GoldbachProgression

def tpsi (χ : DirichletCharacter ℂ q) (b : ℕ) :=
  ∑ p ∈ range (b+1), χ (p : ZMod q) * (theta p : ℂ)

def oneSum (χ : DirichletCharacter ℂ q) (a b : ℕ) :=
  ∑ p ∈ samples a b, χ (p : ZMod q) * (logWeight p : ℂ)

theorem no_powers [NeZero q] (χ : DirichletCharacter ℂ q) (hj : 1 ≤ j) :
    ‖tpsi χ j - twistedVonMangoldt χ j‖ ≤ 2 * Real.sqrt j * Real.log j := by
  rw [norm_sub_rev,tpsi,twistedVonMangoldt,← sum_sub_distrib]
  have h0 : ∑ p ∈ range (j+1), excess p = ∑ p ∈ Icc 1 j, excess p := by
    have h1 : Icc 1 j ⊆ range (j+1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hp).2)
    symm
    refine sum_subset h1 fun p hp hx => ?_
    have h2 := mem_range.mp hp
    have h3 : p = 0 := by by_contra h;exact hx (mem_Icc.mpr ⟨by omega,by omega⟩)
    simp [excess_eq,h3]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h0.trans_le (excess_sum hj)))
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    ← excess,abs_of_nonneg (excess_pos p)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one (p:ZMod q))
    (excess_pos p)

theorem one_diff (χ : DirichletCharacter ℂ q) (hab : a ≤ b) :
    oneSum χ a b = tpsi χ b - tpsi χ a := by
  have hu : range (a+1) ⊆ range (b+1) := range_mono (by omega)
  have he : range (b+1) \ range (a+1) = Ioc a b := by
    ext p
    rw [Finset.mem_sdiff,mem_range,mem_range,mem_Ioc]
    omega
  rw [oneSum,tpsi,tpsi,← sum_sdiff_eq_sub hu,he,samples,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> simp [hp,theta,logWeight]

#print axioms no_powers
#print axioms one_diff

end ZwsAudit.Box
end
