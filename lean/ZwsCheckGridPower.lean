import ZwsCheckGridTransport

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


def domain (n : ℕ) (X : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ 2*m < n ∧ Squarefree m ∧ ∀ p ∈ m.primeFactorsList, X ≤ p

theorem thresholds (ha : 4*Real.log n^(3*j) ≤ x) (hb : (D₀*Real.log n+2)^(4*j) ≤ x)
    (hm : domain n x m) : High n j m ∧ spaced n j D₀ m :=
  ⟨⟨hm.1,hm.2.1,hm.2.2.1,fun p hp => ha.trans (hm.2.2.2 p hp)⟩,
    fun p hp => hb.trans (hm.2.2.2 p hp)⟩

theorem fine_enough (hj : 32 ≤ j) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 2*Real.log n^2 ≤ (n:ℝ)^(x/(8*j)) ∧
      4*Real.log n^(3*j) ≤ (n:ℝ)^x ∧
      ((n:ℝ)^(x/(8*j))*Real.log n+2)^(4*j) ≤ (n:ℝ)^x := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  let y := x/(8*j)
  have hy : 0 < y := by unfold y;positivity
  filter_upwards [Hinge.slow 2 2 hy,Hinge.slow 4 (3*j) hx,Box.log_high 2,
    eventually_ge_atTop 1] with n hh hz hl hn
  refine ⟨hh,hz,?_⟩
  have hn1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : 2 ≤ (n:ℝ)^y := by nlinarith only [hh,hl]
  have hq : (n:ℝ)^y*Real.log n+2 ≤ (n:ℝ)^y * (n:ℝ)^y := by
    nlinarith only [hu,mul_le_mul_of_nonneg_left
      (show Real.log n + 1 ≤ (n:ℝ)^y by nlinarith only [hh,hl]) (by positivity : 0 ≤ (n:ℝ)^y)]
  refine (pow_le_pow_left₀ (by have : 0 ≤ Real.log n := Real.log_natCast_nonneg _;positivity) hq (4*j)).trans_eq ?_
  rw [← Real.rpow_add hn1,← Real.rpow_mul_natCast hn1.le,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  unfold y
  field_simp
  ring

theorem power_grid (g₀ : Global) (hj : 32 ≤ j) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, Even n →
      Transfer n ((n:ℝ)^(x/(8*j))) (1/(2*j)) (4+128/j) (domain n ((n:ℝ)^x)) := by
  filter_upwards [transport g₀ hj,fine_enough hj hx,eventually_ge_atTop 2] with n hh hf hn ev
  exact (hh ev _ hf.1).weaken (fun _ => thresholds hf.2.1 hf.2.2) hn ev le_rfl

#print axioms power_grid

end ZwsAudit.Grid
end
