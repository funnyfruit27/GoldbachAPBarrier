import ZwsCheckCapForce

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem test_cost (hx : x < 1/2) (hK : K ≤ 1) (m : ℕ)
    (hc : (1-2*x)⁻¹ < ∑ i ∈ range m, ((1-K)/2)^i / (i.factorial:ℝ)) :
    K < balanceCoeff x := by
  have h := hc.trans_le (Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ (1-K)/2) m)
  have he : 0 < 1-2*x := by linarith
  have ht := (Real.log_lt_iff_lt_exp (inv_pos.mpr he)).mpr h
  rw [Real.log_inv] at ht
  unfold balanceCoeff integralCost
  linarith

theorem first_cost : (1919:ℝ)/2000 < balanceCoeff (1/100) := by
  apply test_cost (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ,Nat.factorial]

theorem second_cost : (553:ℝ)/1000 < balanceCoeff (1/10) := by
  apply test_cost (by norm_num) (by norm_num) 5
  norm_num [sum_range_succ,Nat.factorial]

theorem third_cost : (43:ℝ)/1000 < balanceCoeff (19/100) := by
  apply test_cost (by norm_num) (by norm_num) 6
  norm_num [sum_range_succ,Nat.factorial]

def passes (n : ℕ) (t : ℝ) : Prop :=
  (1919/2000)*bench n < signed n t (1/100) (2/100) ∧
  (553/1000)*bench n < signed n t (1/10) (11/100) ∧
  (43/1000)*bench n < signed n t (19/100) (1/5)

theorem joint_forcing (g : Global) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n → passes n t := by
  obtain ⟨s,hs,hh,h1⟩ := required_share g (y:=2/100) (by norm_num [Hinge.band]) first_cost
  obtain ⟨u,hu,_,h2⟩ := required_share g (y:=11/100) (by norm_num [Hinge.band]) second_cost
  obtain ⟨v,hv,_,h3⟩ := required_share g (y:=1/5) (by norm_num [Hinge.band]) third_cost
  refine ⟨min s (min u v),lt_min hs (lt_min hu hv),(min_le_left _ _).trans_lt hh,
    fun t ht he => ?_⟩
  obtain ⟨h4,h5⟩ := le_min_iff.mp he
  obtain ⟨h6,h7⟩ := le_min_iff.mp h5
  filter_upwards [h1 t ht h4,h2 t ht h6,h3 t ht h7] with n ha hb hc ev hm
  exact ⟨ha ev hm,hb ev hm,hc ev hm⟩

def Missing : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → ¬passes n t

theorem joint_route (g : Global) (h : Missing) : Sieve.Original := by
  obtain ⟨δ,hδ,_,hh⟩ := joint_forcing g
  obtain ⟨t,ht,hu,hc⟩ := h δ hδ
  apply goal_of_escape
  filter_upwards [hh t ht hu,hc] with n hn hm ev hg
  exact lt_of_not_ge fun hsmall => hm ev hg (hn ev hsmall)

#print axioms first_cost
#print axioms second_cost
#print axioms third_cost
#print axioms joint_forcing
#print axioms joint_route

end ZwsAudit.Cap
end
