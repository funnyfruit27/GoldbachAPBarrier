import ZwsCheckBoxPacket
import ZwsCheckHingeBudget

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {F₀ : Finset Tile}

def exposure (F₀ : Finset Tile) (m : ℕ) := ∑ b ∈ F₀, b.stake m
def volume (F₀ : Finset Tile) := ∑ b ∈ F₀, b.base
def costSum (F₀ : Finset Tile) := ∑ b ∈ F₀, b.coeff

def Valid (n j : ℕ) (F₀ : Finset Tile) : Prop :=
  (∀ b ∈ F₀, b.ok n j) ∧ costSum F₀ ≤ (n:ℝ)^((1/(j:ℝ))/2)

theorem projection_cost (he : Estimate n j t δ c) (ha : Cap.level n t ≤ a)
    (hs : S ⊆ samples a n) (hf : ∀ b ∈ F₀, b.ok n j) :
    (∑ p ∈ S, logWeight p * exposure F₀ (n-p)) ≤
      volume F₀ * sigma n * c + costSum F₀ * (n:ℝ)^(1-δ) := by
  simp only [exposure,mul_sum,volume,costSum,sum_mul]
  rw [sum_comm,← sum_add_distrib]
  exact sum_le_sum fun b hb => (b.projection (hf b hb) hs).trans (b.price (hf b hb) he ha)

theorem absorb (hj : 32 ≤ j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ F₀ : Finset Tile, Valid n j F₀ →
      costSum F₀ * (n:ℝ)^(1-1/(j:ℝ)) ≤ ε * bench n := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h0 : 0 < 1/(j:ℝ)/2 := by positivity
  filter_upwards [powers_enough h0 (9/ε),eventually_ge_atTop 72] with n hh hn ev F₀ hf
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh)
    (by positivity : 0 ≤ (n:ℝ)^(1/(j:ℝ)/2) * (n:ℝ)^(1-1/(j:ℝ)))
  rw [mul_right_comm _ ε,← Real.rpow_add hn',← Real.rpow_add hn',
    show 1/(j:ℝ)/2+(1/(j:ℝ)/2+(1-1/(j:ℝ)))=1 by ring,Real.rpow_one] at hu
  refine (mul_le_mul_of_nonneg_right hf.2 (by positivity)).trans ?_
  rw [← Real.rpow_add hn']
  linarith only [hu,mul_le_mul_of_nonneg_left (Hinge.size_budget hn ev) he.le]

theorem aggregate (g : Global) (hj : 32 ≤ j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ F₀ : Finset Tile, Valid n j F₀ →
      ∀ S : Finset ℕ, S ⊆ samples (n/2) n →
        (∑ p ∈ S, logWeight p * exposure F₀ (n-p)) ≤
          volume F₀ * sigma n * (4+64/(j:ℝ)) + ε*bench n := by
  have h : (32:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have ht : 0 < 1/4 - 2/(j:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have hy : 1/4 - 2/(j:ℝ) < 1/4 := sub_lt_self _ (by positivity)
  filter_upwards [uniform g hj,ready (U:=∅) (by simp [primes]) ht hy,absorb hj he] with
    n hu hr ha ev F₀ hf S hs
  exact (projection_cost (hu ev) (hr ev).2.2.2 hs hf.1).trans
    (add_le_add_right (ha ev F₀ hf) _)

#print axioms projection_cost
#print axioms aggregate

end ZwsAudit.Box
end
