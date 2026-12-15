import ZwsCheckCapPartition

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def signed (n : ℕ) (t x y : ℝ) := Hinge.balancedMass n (n/2) (5*n/8) t x y
def balanceCoeff (x : ℝ) := 1 - integralCost x

theorem residual (g : Global) (hv : Hinge.band x y) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < x ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        (balanceCoeff x-ε)*bench n < signed n t x y ∧
        signed n t x y < (1+ε)*bench n := by
  obtain ⟨δ,h1,_,h3⟩ := Hinge.split_forced g hv he
  have hx : 0 < x := by linarith only [hv.1]
  refine ⟨min δ (x/2),lt_min h1 (by positivity),(min_le_right _ _).trans_lt
    (by linarith : x/2 < x),fun t ht hu => ?_⟩
  have h4 : t < x := ((hu.trans (min_le_right _ _))).trans_lt (by linarith)
  filter_upwards [h3 t ht (hu.trans (min_le_left _ _)),triple_integral g ht h4 hv,whole_window]
    with n hn hm hw ev hs
  obtain ⟨h5,h6⟩ := abs_lt.mp (hn ev hs)
  unfold balanceCoeff signed
  constructor
  · linarith only [hm ev,h5]
  linarith only [h6,Hinge.prime3_nn (hw ev).1 t x]

theorem required_share (g : Global) (hv : Hinge.band x y) (hk : K < balanceCoeff x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < x ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        K * bench n < signed n t x y := by
  obtain ⟨δ,h1,h2,hh⟩ := residual g hv (sub_pos.mpr hk)
  refine ⟨δ,h1,h2,fun t ht hu => ?_⟩
  filter_upwards [hh t ht hu] with n hn ev hs
  simpa only [sub_sub_cancel] using (hn ev hs).1

def enough (x y K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → signed n t x y ≤ K * bench n

theorem residual_route (g : Global) (hv : Hinge.band x y) (hk : K < balanceCoeff x)
    (h : enough x y K) : Sieve.Original := by
  obtain ⟨δ,hδ,_,hh⟩ := required_share g hv hk
  obtain ⟨t,ht,hu,hc⟩ := h δ hδ
  apply goal_of_escape
  filter_upwards [hh t ht hu,hc] with n hn hm ev hg
  exact lt_of_not_ge fun hsmall => (hn ev hsmall).not_ge (hm ev hg)

#print axioms residual
#print axioms required_share
#print axioms residual_route

end ZwsAudit.Cap
end
