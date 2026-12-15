import ZwsCheckGridInterval

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}

variable {X₀ : ℝ}


def light (n : ℕ) (t : ℝ) := (n:ℝ)^(t/8)

def Gentle (n : ℕ) (t : ℝ) (S : Finset ℕ) (F : ℕ → ℝ) : Prop :=
  Flat ((n:ℝ)^t) ((n:ℝ)^(-(t/2))) S (fun m => F m / light n t)

theorem Gentle.nn (h : Gentle n t S F) (hn : 0 < n) (hm : m ∈ S) : 0 ≤ F m := by
  have hp : 0 < light n t := by unfold light;positivity
  simpa only [zero_mul] using (le_div_iff₀ hp).mp (h.range m hm).1

theorem soft_cap (g₀ : Global) (hj : 32 ≤ j) (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b : ℕ, 2*b < n → ∀ F : ℕ → ℝ,
      Gentle n (step j x) (zone n a b ((n:ℝ)^x)) F →
      (∑ m ∈ zone n a b ((n:ℝ)^x), F m * theta (n-m)) ≤
      (∑ m ∈ zone n a b ((n:ℝ)^x), F m) * (sigma n*gain j) +
        sigma n * (n:ℝ)^(1-step j x/8) := by
  filter_upwards [interval g₀ hj hx hx',eventually_ge_atTop 1] with n hc hn ev a b hb F hf
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < light n (step j x) := by unfold light;positivity
  have h := hc ev a b hb _ hf
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at h
  rw [div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne',mul_assoc _ _ (light _ _),light,
    ← Real.rpow_add hn',show 1-step j x/4 + step j x/8 = 1-step j x/8 by ring] at h
  exact h

theorem remainder (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → sigma n * (n:ℝ)^(1-t/8) ≤ ε * bench n := by
  filter_upwards [powers_enough (show 0<t/8 by positivity) (9/ε),eventually_ge_atTop 72]
    with n hh hn ev
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hz := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh)
    (show 0 ≤ (n:ℝ)^(1-t/8) by positivity)
  rw [mul_right_comm _ ε,← Real.rpow_add hp,show t/8+(1-t/8)=1 by ring,Real.rpow_one] at hz
  have h1 := mul_le_mul_of_nonneg_left hz (zero_le_one.trans (sigma_ge (by omega) ev))
  linarith only [h1,mul_le_mul_of_nonneg_left (Hinge.sigma_budget hn ev) he.le]

#print axioms soft_cap
#print axioms remainder

end ZwsAudit.Grid
end
