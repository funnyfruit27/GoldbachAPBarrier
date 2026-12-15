import ZwsCheckHingeRank

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S : Finset ℕ}

theorem squares_tail (hu : 1 ≤ u) (hn : u ≤ n) :
    (∑ d ∈ Ico u n, (n:ℝ)/((d:ℝ)+1)^2) ≤ (n:ℝ)/u := by
  let f (d : ℕ) : ℝ := -(n:ℝ)/d
  calc
    _ ≤ ∑ d ∈ Ico u n, (f (d+1)-f d) := by
      refine sum_le_sum fun d hd => ?_
      have hp : 0 < (d:ℝ) := by exact_mod_cast hu.trans (mem_Ico.mp hd).1
      unfold f
      push_cast
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [sum_Ico_sub f hn]
      dsimp [f]
      rw [neg_div,neg_div]
      linarith only [show (0:ℝ) ≤ (n:ℝ) / n by positivity]

theorem repeated_count (hw : Window n a b) (hs : S ⊆ samples a b)
    (hu : 1 ≤ u) (hn : u ≤ n) (hr : ∀ p ∈ S, u < (n-p).minFac ∧ ¬Squarefree (n-p)) :
    (S.card:ℝ) ≤ (n:ℝ)/u := by
  let D (d : ℕ) := (samples a b).filter fun p => (d+1)^2 ∣ n-p
  have hs' : S ⊆ (Ico u n).biUnion D := by
    intro p hp
    obtain ⟨h1,h2⟩ := hr p hp
    rw [Nat.squarefree_iff_prime_squarefree] at h2
    push Not at h2
    obtain ⟨q,hq,hd⟩ := h2
    have hqm := dvd_of_mul_left_dvd hd
    have h3 := Nat.minFac_le_of_dvd hq.two_le hqm
    have h4 := Nat.le_of_dvd (gap_pos hw (hs hp)) hqm
    have hq1 := hq.one_lt
    refine mem_biUnion.mpr ⟨q-1,mem_Ico.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨hs hp,?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q),pow_two]
    exact hd
  refine le_trans ?_ (squares_tail hu hn)
  have hcard := (card_le_card hs').trans card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun d _ => ?_
  have h := multi_count hw ((d+1)^2)
  push_cast at h
  exact h

#print axioms repeated_count

end ZwsAudit.Hinge
end
