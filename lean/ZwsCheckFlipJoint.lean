import ZwsCheckFlipGain

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem at_hundredth : area (1/2) - area (1/100) < 559/25 := by
  have h : Real.log 99 < 23/5 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<99)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤23/5) 12)
    norm_num [sum_range_succ,Nat.factorial]
  have hh : Real.log 99 = Real.log (1-1/100)-Real.log (1/100) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  unfold area
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  norm_num at hh ⊢
  linarith

theorem previous_gain : (624:ℝ)/1000 < gain (1/100) (2/100) := by
  unfold gain
  linarith only [first_cost,at_hundredth]

theorem narrow_gain : (735:ℝ)/1000 < gain (1/100) (201/20000) := by
  unfold gain
  linarith only [first_cost,at_hundredth]

def both (n : ℕ) (t : ℝ) : Prop :=
  (624/1000)*bench n < residual n t (1/100) (2/100) ∧
  (735/1000)*bench n < residual n t (1/100) (201/20000)

theorem forced (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n → both n t := by
  obtain ⟨u,hu,hh,h1⟩ := high_needed g (by norm_num [Hinge.band]) previous_gain
  obtain ⟨v,hv,_,h2⟩ := high_needed g (by norm_num [Hinge.band]) narrow_gain
  refine ⟨min u v,lt_min hu hv,(min_le_left _ _).trans_lt hh,fun t ht he => ?_⟩
  obtain ⟨h3,h4⟩ := le_min_iff.mp he
  filter_upwards [h1 t ht h3,h2 t ht h4] with n ha hb ev hm
  exact ⟨ha ev hm,hb ev hm⟩

def obstacle : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → ¬both n t

theorem close (g : Global) (h : obstacle) : Sieve.Original := by
  obtain ⟨δ,hδ,_,hh⟩ := forced g
  obtain ⟨t,ht,hu,hc⟩ := h δ hδ
  apply goal_of_escape
  filter_upwards [hh t ht hu,hc] with n hn hm ev hg
  exact lt_of_not_ge fun hsmall => hm ev hg (hn ev hsmall)

#print axioms at_hundredth
#print axioms previous_gain
#print axioms narrow_gain
#print axioms forced
#print axioms close

end ZwsAudit.Flip
end
