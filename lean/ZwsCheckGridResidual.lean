import ZwsCheckGridWindow
import ZwsCheckGridScale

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


def sampled (n : ℕ) (x : ℝ) (F : ℕ → ℝ) :=
  ∑ p ∈ Box.cloud n x, logWeight p * F (n-p)

def damped (n : ℕ) (x y : ℝ) (F : ℕ → ℝ) :=
  ∑ p ∈ Box.cloud n x, logWeight p * (Box.signal n y p - F (n-p))

theorem difference (n : ℕ) (x y : ℝ) (F : ℕ → ℝ) :
    damped n x y F = Flip.residual n x (1/100) y - sampled n x F := by
  have h1 := Box.join (n:=n) (t:=x) (S:=∅) (empty_subset _) y
  simp only [Box.retained,sdiff_empty,Box.carried,sum_empty,add_zero] at h1
  simp only [damped,mul_sub,sum_sub_distrib,h1,sampled]

theorem sample_upper (hw : Window n (n/2) (5*n/8)) (hx : 0 < x)
    (hf : Gentle n t (mid n x) F) :
    sampled n x F ≤ ∑ m ∈ mid n x, F m * theta (n-m) := by
  rw [sampled,sample_identity hw hx]
  refine sum_le_sum_of_subset_of_nonneg (sub_mid hw hx) fun m hm _ => ?_
  exact mul_nonneg (hf.nn (by have := hw.large;omega) hm)
    (by unfold theta;split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl)

theorem price (g₀ : Global) (hj : 32 ≤ j) (hx : 0 < x) (hx' : x ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ F : ℕ → ℝ, Gentle n (step j x) (mid n x) F →
      sampled n x F ≤ (∑ m ∈ mid n x, F m)*(sigma n*gain j) + ε*bench n := by
  obtain ⟨ht,_,_⟩ := step_info hj hx hx'
  filter_upwards [whole_window,soft_cap g₀ hj hx hx',remainder ht he,
    eventually_ge_atTop 2] with n hw h1 h2 hn ev F hf
  refine (sample_upper (hw ev).1 hx hf).trans ?_
  exact (h1 ev _ _ (mid_limit hn) F hf).trans (add_le_add_right (h2 ev) _)

#print axioms difference
#print axioms price

end ZwsAudit.Grid
end
