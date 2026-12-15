import ZwsCheckBoxData
import ZwsCheckBoxProject

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {lo hi : ι → ℕ}

def row (n : ℕ) (lo hi : ι → ℕ) (q : ℕ) :=
  ∑ zf ∈ tuples lo hi, logs zf * (flag (n-val zf) q - localMass (n*val zf) q)

theorem row_eq [NeZero q] (hc : n.Coprime q) (hs : Fits n lo hi) :
    (∑ χ : DirichletCharacter ℂ q, coeff n χ * joint lo hi χ) =
      (q.totient:ℂ) * (row n lo hi q : ℂ) := by
  unfold joint row
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun zf hzf => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [project hc (val_le hs hzf)]
  ring

theorem row_bound [NeZero q] (hc : n.Coprime q) (hK : 0 < K) (h : GoodSingle K)
    (hn : 1 ≤ Real.log n) (hs : Fits n lo hi) (hq : q ≤ n) :
    |row n lo hi q| ≤ loss n K ι := by
  have hCount : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hf (χ : DirichletCharacter ℂ q) : ‖coeff n χ * joint lo hi χ‖ ≤ loss n K ι := by
    by_cases hχ : χ = 1
    · rw [coeff,ite_eq_left hχ,zero_mul,norm_zero]
      exact loss_nn _ hK.le _
    rw [coeff,ite_eq_right hχ,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (joint_bound hK h hn hs hq χ hχ)
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h1 := (norm_sum_le (univ : Finset (DirichletCharacter ℂ q))
      (fun χ => coeff n χ * joint lo hi χ)).trans (sum_le_sum (fun χ _ => hf χ))
  rw [row_eq hc hs,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    sum_const,card_univ,hCount,nsmul_eq_mul] at h1
  exact (mul_le_mul_iff_right₀ hp).mp h1

#print axioms row_eq
#print axioms row_bound

end ZwsAudit.Box
end
