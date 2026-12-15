import ZwsCheckGridResidual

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


def small (n : ℕ) (x : ℝ) (F : ℕ → ℝ) : Prop :=
  Gentle n (step 12800 x) (mid n x) F ∧
    (∑ m ∈ mid n x, F m) ≤ expected (n/2) (5*n/8)/10

def challenge (n : ℕ) (x : ℝ) : Prop :=
  ∀ F : ℕ → ℝ, small n x F →
    (2/9)*bench n < damped n x (2/100) F ∧ (1/3)*bench n < damped n x (201/20000) F

theorem low (g₀ : Global) (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ F : ℕ → ℝ, small n x F →
      sampled n x F ≤ (803/2000)*bench n := by
  filter_upwards [price g₀ (j:=12800) (by decide) hx hx' (ε:=1/2000) (by norm_num),
    eventually_ge_atTop 2] with n hh hn ev F hf
  have h1 := hh ev F hf.1
  have h2 := mul_le_mul_of_nonneg_right hf.2 (zero_le_one.trans (sigma_ge hn ev))
  rw [div_mul_eq_mul_div,← bench] at h2
  rw [show gain 12800 = 401/100 by norm_num [gain]] at h1
  linarith only [h1,h2]

theorem both (g₀ : Global) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ ∀ x : ℝ, 0 < x → x ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n → challenge n x := by
  obtain ⟨d,hd,hu,hf⟩ := Flip.forced g₀
  refine ⟨d,hd,hu,fun x hx he => ?_⟩
  filter_upwards [hf x hx he,low g₀ hx (by linarith),eventually_ge_atTop 72]
    with n hh h1 hn ev hm
  intro F hs
  have hl := h1 ev F hs
  obtain ⟨ha,hb⟩ := hh ev hm
  have hp := Hinge.size_budget hn ev
  have h0 := Nat.cast_nonneg (α:=ℝ) n
  rw [difference,difference]
  constructor <;> linarith only [ha,hb,hp,h0,hl]

def outstanding : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x : ℝ, 0 < x ∧ x ≤ δ ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → ¬challenge n x

theorem route (g₀ : Global) (h : outstanding) : Sieve.Original := by
  obtain ⟨δ,hδ,_,hh⟩ := both g₀
  obtain ⟨x,hx,hu,hc⟩ := h δ hδ
  apply goal_of_escape
  filter_upwards [hh x hx hu,hc] with n hn hm ev hg
  exact lt_of_not_ge fun hsmall => hm ev hg (hn ev hsmall)

#print axioms low
#print axioms both
#print axioms route

end ZwsAudit.Grid
end
