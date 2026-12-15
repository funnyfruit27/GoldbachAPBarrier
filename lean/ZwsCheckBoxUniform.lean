import ZwsCheckBoxFamily

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

theorem rate (hx : (32:ℝ) ≤ x) :
    (1+1/x)^2/(1/4-2/x) ≤ 4+64/x := by
  have hxp : 0 < x := by linarith
  have hd : 0 < (1:ℝ)/4 - 2/x := sub_pos.mpr ((div_lt_iff₀ hxp).mpr (by linarith))
  rw [div_le_iff₀ hd]
  field_simp
  nlinarith

theorem uniform (g : Global) (hj : 32 ≤ j) :
    ∀ᶠ n : ℕ in atTop, Even n → Estimate n j (1/4-2/j) (1/j) (4+64/j) := by
  have h : (32:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have ht : 0 < 1/4 - 2/(j:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have hy : 1/4 - 2/(j:ℝ) < 1/4 := sub_lt_self _ (by positivity)
  have hβ : 0 < 1/(j:ℝ) := by positivity
  have hz := family (j:=j) (δ:=1/(j:ℝ)) g hβ (by omega) hβ
    (by field_simp;exact le_rfl) ht hy (by rw [show 2/(j:ℝ)=2*(1/j) by ring];linarith only [hβ])
  filter_upwards [hz,eventually_ge_atTop 2] with n hh hn ev
  exact (hh ev).weaken hn ev (rate h)

theorem cap_four (g : Global) (he : 0 < ε) :
    ∃ j : ℕ, 32 ≤ j ∧ ∀ᶠ n : ℕ in atTop, Even n →
      Estimate n j (1/4-2/j) (1/j) (4+ε) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (64/ε) 32)
  have h : (32:ℝ) < j := (le_max_right _ _).trans_lt hj
  have hp : 0 < (j:ℝ) := by linarith
  have hl : 32 ≤ j := by exact_mod_cast h.le
  have hx : 64/(j:ℝ) ≤ ε := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp ((le_max_left _ _).trans hj.le))
  refine ⟨j,hl,?_⟩
  filter_upwards [uniform g hl,eventually_ge_atTop 2] with n hf hn ev
  exact (hf ev).weaken hn ev (add_le_add_right hx _)

#print axioms uniform
#print axioms cap_four

end ZwsAudit.Box
end
