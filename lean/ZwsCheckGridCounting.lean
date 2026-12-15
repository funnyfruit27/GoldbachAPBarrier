import ZwsCheckGridExcess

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


def bandSet (n : ℕ) (x y : ℝ) : Finset ℕ :=
  (Icc 1 n).filter fun r : ℕ => |(r:ℝ)-x| ≤ y
def multiples (n d : ℕ) := (range n.succ).filter fun r => r ≠ 0 ∧ d ∣ r

theorem band_card (n : ℕ) (hy : 0 ≤ y) (x : ℝ) :
    ((bandSet n x y).card : ℝ) ≤ 2*y+1 := by
  let S := bandSet n x y
  by_cases hh : S.Nonempty
  · have hu : S ⊆ (Icc (S.min' hh) (S.max' hh) : Finset ℕ) :=
      fun p i => mem_Icc.mpr ⟨min'_le _ _ i,le_max' _ _ i⟩
    have hc := card_le_card hu
    rw [Nat.card_Icc] at hc
    have hd : S.min' hh ≤ S.max' hh := min'_le _ _ (max'_mem _ _)
    have hm := abs_le.mp (mem_filter.mp (min'_mem S hh)).2
    have hx := abs_le.mp (mem_filter.mp (max'_mem S hh)).2
    change (S.card:ℝ) ≤ _
    have h := Nat.cast_le (α:=ℝ) |>.mpr hc
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at h
    linarith only [h,hm.1,hx.2]
  rw [show bandSet n x y = ∅ from not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  positivity

theorem many_dvd (n d : ℕ) : ((multiples n d).card:ℝ) ≤ (n:ℝ)/d := by
  rw [multiples,Nat.card_multiples']
  exact Nat.cast_div_le

theorem square_count (hu : 1 ≤ u) (hn : u ≤ n) (hs : S ⊆ Icc 1 n)
    (hr : ∀ m ∈ S, ¬Squarefree m ∧ ∀ p ∈ m.primeFactorsList, u < p) :
    (S.card:ℝ) ≤ (n:ℝ)/u := by
  let D := fun d : ℕ => multiples n ((d+1)^2)
  have hh : S ⊆ (Ico u n).biUnion D := by
    intro m hm
    obtain ⟨h1,h2⟩ := hr m hm
    obtain ⟨ha,hb⟩ := mem_Icc.mp (hs hm)
    rw [Nat.squarefree_iff_prime_squarefree] at h1
    push Not at h1
    obtain ⟨p,hp,hd⟩ := h1
    have hv := dvd_of_mul_left_dvd hd
    have hl := h2 p ((Nat.mem_primeFactorsList (by omega : m ≠ 0)).mpr ⟨hp,hv⟩)
    have hx := Nat.le_of_dvd (by omega : 0 < m) hv
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p),pow_two]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans card_biUnion_le)
  rw [Nat.cast_sum] at hc
  refine hc.trans (le_trans (sum_le_sum fun d _ => many_dvd n ((d+1)^2)) ?_)
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using Hinge.squares_tail hu hn

#print axioms band_card
#print axioms square_count

end ZwsAudit.Grid
end
