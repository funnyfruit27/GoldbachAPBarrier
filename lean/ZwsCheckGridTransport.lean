import ZwsCheckGridError
import ZwsCheckGridState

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


def Transfer (n : ℕ) (D₀ δ C : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ (S : Finset ℕ) (w F : ℕ → ℝ), (∀ m ∈ S, P m) → controls n D₀ S w F →
    (∑ m ∈ S, w m * theta (n-m)) ≤
      (∑ m ∈ Icc 1 n, F m) * (sigma n*C) + (n:ℝ)^(1-δ)

theorem transport (g₀ : Global) (hj : 32 ≤ j) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D₀ : ℝ, 2*Real.log n^2 ≤ D₀ →
      Transfer n D₀ (1/(2*j)) (4+128/j)
        (fun m => High n j m ∧ spaced n j D₀ m) := by
  filter_upwards [state g₀ hj,short_error hj] with n hv hh ev D₀ hd
  intro S w F hs hc
  have ht := hv ev D₀ hd
  have hz := all_ranks ht (fun m h => (hs m h).1) (fun m h => (hs m h).2) hc
  have eq : (∑ m ∈ S, w m * theta (n-m)) = ∑ m ∈ S, w m * pay n m := by
    refine sum_congr rfl fun m hm => ?_
    have := (hs m hm).1.2.1
    rw [pay,ite_eq_left (by omega : n/2 < n-m)]
  rw [eq]
  exact hz.trans (add_le_add (mul_le_mul_of_nonneg_left
    (compare_coeff ev ht.positive hj) (sum_nonneg fun m _ => hc.2.1 m)) hh)

theorem Transfer.weaken {P Q : ℕ → Prop} (ht : Transfer n D₀ δ c P)
    (hp : ∀ m, Q m → P m) (hn : 2 ≤ n) (ev : Even n) (hε : c ≤ ε) :
    Transfer n D₀ δ ε Q := by
  intro S w F hs hc
  refine (ht S w F (fun m h => hp m (hs m h)) hc).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hε (zero_le_one.trans (sigma_ge hn ev)))
    (sum_nonneg fun m _ => hc.2.1 m)

#print axioms transport

end ZwsAudit.Grid
end
