import ZwsCheckFlipReduction

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def gain (x y : ℝ) := balanceCoeff x - ((x+y)/2)*(area (1/2)-area x)

theorem move_left (hxy : Hinge.band x y) (hk : area (1/2) - area x < K) :
    ∃ ε : ℝ, 0 < ε ∧ ε < x ∧ ε ≤ 1-2*y ∧ area (1/2) - area (x-ε) < K := by
  have hx : 0 < x := by linarith only [hxy.1]
  have hx' : 0 < 1-x := by linarith only [hxy.2.1,hxy.2.2]
  have hy : 0 < 1-2*y := by linarith only [hxy.2.2]
  have hh : ContinuousAt area x := by
    unfold area
    fun_prop (disch := first | exact hx.ne' | exact hx'.ne')
  have hf : ContinuousAt (fun e => area (1/2) - area (x-e)) (0:ℝ) := by
    apply ContinuousAt.sub continuousAt_const
    exact ContinuousAt.comp (f:=fun e => x-e) (g:=area) (by simpa using hh) (by fun_prop)
  have he := hf.eventually (gt_mem_nhds (show area (1/2) - area (x-0) < K by simpa using hk))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hu : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < x := (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  have hv : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1-2*y :=
    (eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,h1,h2,h3,h4⟩ := (hpos.and (hu.and (hv.and (he.filter_mono nhdsWithin_le_nhds)))).exists
  exact ⟨e,h1,h2,h3.le,h4⟩

theorem high_needed (g : Global) (hxy : Hinge.band x y) (h : H < gain x y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < x ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        H*bench n < residual n t x y := by
  have hv : 0 < (x+y)/2 := by linarith only [hxy.1,hxy.2.1]
  have hp : area (1/2)-area x < (balanceCoeff x - H)/((x+y)/2) := by
    rw [lt_div_iff₀ hv]
    unfold gain at h
    linarith only [h]
  obtain ⟨K,hl,hu⟩ := exists_between hp
  obtain ⟨e,he,h1,h2,hk⟩ := move_left hxy hl
  have h3 : H+(x+y)/2*K < balanceCoeff x := by
    linarith only [(lt_div_iff₀ hv).mp hu]
  obtain ⟨δ,hδ,hδ',hw⟩ := required_share g hxy h3
  refine ⟨δ,hδ,hδ',fun t ht hu' => ?_⟩
  filter_upwards [hw t ht hu',bound_two g hxy he h1 h2 hk] with n hn hc ev hm
  have ha := hn ev hm
  rw [split] at ha
  linarith only [ha,hc ev t]

def missing (x y H : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → residual n t x y ≤ H*bench n

theorem route (g : Global) (hxy : Hinge.band x y) (h : H < gain x y)
    (hm : missing x y H) : Sieve.Original := by
  obtain ⟨δ,hδ,_,hh⟩ := high_needed g hxy h
  obtain ⟨t,ht,hu,hc⟩ := hm δ hδ
  apply goal_of_escape
  filter_upwards [hh t ht hu,hc] with n hn hc' ev hg
  exact lt_of_not_ge fun hsmall => (hn ev hsmall).not_ge (hc' ev hg)

#print axioms high_needed
#print axioms route

end ZwsAudit.Flip
end
