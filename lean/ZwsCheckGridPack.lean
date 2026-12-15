import ZwsCheckGridCells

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


def pack (n k : ℕ) (S : Finset ℕ) :=
  (boxes n k).filter (fun f => Box.val f ∈ S)

def pile (n k : ℕ) := (Icc 1 n).filter (fun m => rank m = k)

theorem pack_iff :
    f ∈ pack n k S ↔ f ∈ boxes n k ∧ Box.val f ∈ S := mem_filter

theorem pile_iff :
    m ∈ pile n k ↔ 0 < m ∧ m ≤ n ∧ rank m = k := by
  simp only [pile,mem_filter,mem_Icc,and_assoc,Nat.lt_iff_add_one_le,zero_add]

theorem pack_sum (n k : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ f ∈ pack n k S, w (Box.val f)) =
      ∑ m ∈ S, ((orders n k m).card:ℝ)*w m := by
  rw [pack,← sum_fiberwise_eq_sum_filter]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = ∑ _f ∈ orders n k m, w m := by
      exact sum_congr rfl (fun f h => congrArg w (mem_filter.mp h).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem square_pile (hs : S ⊆ pile n k) (hf : ∀ m ∈ S, Squarefree m) (w : ℕ → ℝ) :
    (∑ f ∈ pack n k S, w (Box.val f)) =
      (k.factorial:ℝ)*∑ m ∈ S, w m := by
  rw [pack_sum,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h1,h2,h3⟩ := pile_iff.mp (hs hm)
  rw [order_exact h1 h2 h3 (hf m hm)]

theorem upper_pile (hw : ∀ m, 0 ≤ w m) (n k : ℕ) :
    (∑ f ∈ pack n k (pile n k), w (Box.val f)) ≤
      (k.factorial:ℝ)*∑ m ∈ pile n k, w m := by
  rw [pack_sum,mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h1,h2,h3⟩ := pile_iff.mp hm
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (order_le h1 h2 h3)) (hw m)

#print axioms square_pile
#print axioms upper_pile

end ZwsAudit.Grid
end
