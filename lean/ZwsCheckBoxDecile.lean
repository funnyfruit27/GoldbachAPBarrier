import ZwsCheckBoxCut

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

def Decile (n : ℕ) (t y K : ℝ) : Prop :=
  ∀ (F₀ : Finset Tile) (S : Finset ℕ), Valid n 6400 F₀ → S ⊆ cloud n t →
    covered n y F₀ S → volume F₀ ≤ expected (n/2) (5*n/8)/10 →
      K*bench n < retained n t y S

theorem after_decile (hn : 72 ≤ n) (ev : Even n) (h : Trim n 6400 t y c)
    (hk : K + 401/1000 ≤ c) : Decile n t y K := by
  intro F₀ S hf hs he hh
  have hz := h F₀ S hf hs he
  have hp := Hinge.size_budget hn ev
  have h0 : 0 ≤ bench n := by linarith only [hp,Nat.cast_nonneg (α:=ℝ) n]
  have hv : volume F₀ * sigma n ≤ bench n / 10 := by
    rw [bench,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hh (zero_le_one.trans (sigma_ge (by omega) ev))
  norm_num only [Nat.cast_ofNat] at hz
  linarith only [hz,hv,mul_le_mul_of_nonneg_right hk h0]

def stable (n : ℕ) (t : ℝ) : Prop :=
  Decile n t (2/100) (2/9) ∧ Decile n t (201/20000) (1/3)

theorem both_deciles (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n → stable n t := by
  obtain ⟨d,hd,hd',hh⟩ := Flip.forced g
  refine ⟨d,hd,hd',fun t ht ht' => ?_⟩
  filter_upwards [hh t ht ht',robust g (j:=6400) (by norm_num) ht
    (ε:=1/2000) (by norm_num),eventually_ge_atTop 72] with n h r hn ev hm
  obtain ⟨ha,hb⟩ := h ev hm
  exact ⟨after_decile hn ev (r ev _ _ ha) (by norm_num),
    after_decile hn ev (r ev _ _ hb) (by norm_num)⟩

def obstruction : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → ¬stable n t

theorem route (g : Global) (h : obstruction) : Sieve.Original := by
  obtain ⟨δ,hδ,_,hh⟩ := both_deciles g
  obtain ⟨t,ht,hu,hc⟩ := h δ hδ
  apply goal_of_escape
  filter_upwards [hh t ht hu,hc] with n hn hm ev hg
  exact lt_of_not_ge fun hsmall => hm ev hg (hn ev hsmall)

#print axioms after_decile
#print axioms both_deciles
#print axioms route

end ZwsAudit.Box
end
