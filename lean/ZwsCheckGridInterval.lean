import ZwsCheckGridPrice
import ZwsCheckGridAbsorb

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


def step (j : ℕ) (ρ : ℝ) := ρ/(8*j)
def gain (j : ℕ) := 4+(128:ℝ)/j

theorem step_info (hj : 32 ≤ j) (hx : 0 < x) (hx' : x ≤ 1) :
    0 < step j x ∧ step j x/2 ≤ 1/(2*j) ∧ 0 ≤ gain j ∧ gain j ≤ 8 := by
  have hp : (32:ℝ) ≤ j := by exact_mod_cast hj
  have hh : (0:ℝ) < j := by linarith
  unfold step gain
  refine ⟨by positivity,?_,by positivity,?_⟩
  · field_simp
    linarith
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hh]
  linarith

theorem interval (g₀ : Global) (hj : 32 ≤ j) (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b : ℕ, 2*b < n → ∀ w : ℕ → ℝ,
      Flat ((n:ℝ)^(step j x)) ((n:ℝ)^(-(step j x/2))) (zone n a b ((n:ℝ)^x)) w →
      (∑ m ∈ zone n a b ((n:ℝ)^x), w m * theta (n-m)) ≤
      (∑ m ∈ zone n a b ((n:ℝ)^x), w m) * (sigma n*gain j) +
        sigma n * (n:ℝ)^(1-step j x/4) := by
  obtain ⟨ht,hd,hc,hg⟩ := step_info hj hx hx'
  filter_upwards [regular hj hx hx',power_grid g₀ hj hx,absorb ht hd hg hc,
    eventually_ge_atTop 2] with n h ht' he hn ev a b hb w hw
  exact (local_price h (ht' ev) hn ev hc hb hw).trans (add_le_add_right (he ev) _)

theorem flat_four (g₀ : Global) (he : 0 < ε) (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b : ℕ, 2*b < n → ∀ w : ℕ → ℝ,
        Flat ((n:ℝ)^α) ((n:ℝ)^(-(α/2))) (zone n a b ((n:ℝ)^x)) w →
        (∑ m ∈ zone n a b ((n:ℝ)^x), w m * theta (n-m)) ≤
        (∑ m ∈ zone n a b ((n:ℝ)^x), w m)*(sigma n*(4+ε)) +
          sigma n * (n:ℝ)^(1-α/4) := by
  obtain ⟨j,hj,hc⟩ := choose_index he
  refine ⟨step j x,(step_info hj hx hx').1,?_⟩
  filter_upwards [interval g₀ hj hx hx',eventually_ge_atTop 2] with n ha hn ev a b hb w hw
  exact (ha ev a b hb w hw).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (zero_le_one.trans (sigma_ge hn ev)))
    (sum_nonneg (fun m hm => (hw.range m hm).1))) _)

#print axioms interval
#print axioms flat_four

end ZwsAudit.Grid
end
