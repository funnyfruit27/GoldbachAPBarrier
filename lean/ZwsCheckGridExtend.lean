import ZwsCheckGridZone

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


structure Flat (D₀ x : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ x
  range : ∀ m ∈ S, 0 ≤ w m ∧ w m ≤ 1
  smooth : ∀ m ∈ S, ∀ r ∈ S, (hist D₀ m).Perm (hist D₀ r) → w m ≤ w r + x

def extend (S T : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) (m : ℕ) :=
  (if m ∈ S then w m else 0) + x + (if m ∈ T then (1:ℝ) else 0)

theorem soft (hw : Flat D₀ x S w) (T : Finset ℕ) (m : ℕ) :
    0 ≤ extend S T w x m := by
  unfold extend
  refine add_nonneg (add_nonneg ?_ hw.nonneg) (by split <;> norm_num)
  split
  next hm => exact (hw.range m hm).1
  exact le_rfl

theorem extend_sum (hs : S ⊆ Icc 1 n) (T : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (∑ m ∈ Icc 1 n, extend S T w x m) ≤ (∑ m ∈ S, w m) + n*x + T.card := by
  unfold extend
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  have he : (Icc 1 n).filter (· ∈ S) = S := by
    ext m;rw [mem_filter,and_iff_right_of_imp fun h => hs h]
  have ht : (Icc 1 n).filter (· ∈ T) ⊆ T := fun _ h => (mem_filter.mp h).2
  rw [he,sum_const,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul,nsmul_eq_mul,mul_one]
  exact add_le_add_right (Nat.cast_le.mpr (card_le_card ht)) _

theorem valid (h : Regular n D₀ X₀) (hb : 2*b < n)
    (hw : Flat D₀ x (zone n a b X₀) w) :
    controls n D₀ (zone n a b X₀) w
      (extend (zone n a b X₀) (defects n a b D₀ X₀) w x) := by
  refine ⟨hw.range,soft hw _,fun m hm r hr he => ?_⟩
  unfold extend
  by_cases hg : r ∈ defects n a b D₀ X₀
  · rw [ite_eq_left hg]
    refine (hw.range m hm).2.trans (le_add_of_nonneg_left (add_nonneg ?_ hw.nonneg))
    split
    next hx => exact (hw.range r hx).1
    exact le_rfl
  have hr' := inside_zone h hb hm hr he hg
  rw [ite_eq_right hg,add_zero,ite_eq_left hr']
  exact hw.smooth m hm r hr' he

#print axioms valid
#print axioms extend_sum

end ZwsAudit.Grid
end
