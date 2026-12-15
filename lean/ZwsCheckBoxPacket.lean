import ZwsCheckBoxUniform

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

structure Tile where
  rank : ℕ
  lo : Fin rank → ℕ
  hi : Fin rank → ℕ
  coeff : ℝ

def Tile.ok (b : Tile) (n j : ℕ) : Prop :=
  Fits n b.lo b.hi ∧ Tall n j b.lo ∧ 0 ≤ b.coeff

def Tile.base (b : Tile) := b.coeff * size b.lo b.hi

def Tile.bill (b : Tile) (n a : ℕ) := b.coeff * reflected n a b.lo b.hi

def Tile.stake (b : Tile) (m : ℕ) :=
  b.coeff * ∑ zf ∈ tuples b.lo b.hi with val zf = m, logs zf

theorem Tile.price (b : Tile) (hb : b.ok n j)
    (h : Estimate n j t δ c) (ha : Cap.level n t ≤ a) :
    b.bill n a ≤ b.base * sigma n * c + b.coeff * (n:ℝ)^(1-δ) := by
  have hh := mul_le_mul_of_nonneg_left (h _ b.lo b.hi hb.1 hb.2.1 a ha) hb.2.2
  rw [mul_add,← mul_assoc,← mul_assoc] at hh
  exact hh

theorem Tile.projection (b : Tile) (hb : b.ok n j) (hs : S ⊆ samples a n) :
    (∑ p ∈ S, logWeight p * b.stake (n-p)) ≤ b.bill n a := by
  let f := fun zf : Fin b.rank → ℕ => n-val zf
  have he (p : ℕ) (hp : p ∈ S) :
      logWeight p * b.stake (n-p) =
       b.coeff * ∑ zf ∈ selected n a b.lo b.hi with f zf = p,
         logs zf * logWeight (n-val zf) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp (hs hp)
    obtain ⟨h3,h4⟩ := mem_Ioc.mp h1
    have eq : (tuples b.lo b.hi).filter (fun zf => val zf = n-p) =
        (selected n a b.lo b.hi).filter (fun zf => f zf = p) := by
      ext zf
      simp only [selected,mem_filter,f]
      refine ⟨fun h => ⟨⟨h.1,?_⟩,by omega⟩,fun h => ⟨h.1.1,?_⟩⟩
      · rw [h.2,Nat.sub_sub_self h4]
        exact ⟨h3,h2⟩
      have hv := val_le hb.1 h.1.1
      omega
    rw [Tile.stake,mul_left_comm,eq,mul_sum]
    congr 1
    refine sum_congr rfl fun zf hz => ?_
    rw [show n-val zf = p from (mem_filter.mp hz).2,mul_comm]
  rw [sum_congr rfl he,← mul_sum,Tile.bill]
  refine mul_le_mul_of_nonneg_left ?_ hb.2.2
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun zf _ _ =>
    mul_nonneg (logs_nn _) (Real.log_natCast_nonneg _)

#print axioms Tile.price
#print axioms Tile.projection

end ZwsAudit.Box
end
