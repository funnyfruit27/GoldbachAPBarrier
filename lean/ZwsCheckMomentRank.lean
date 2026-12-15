import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Tail

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

/- Rank k here has k+1 coordinates, as in AquilaSpline.FiniteRank. -/
def part (q : ℝ → ℝ) (k : ℕ) (R : ℝ) (f : ℝ → ℝ) :=
  rankMass (k:=k) R (fun x => ENNReal.ofReal (q (diff f x)))

lemma part_le (hq : ∀ y, q y ≤ |y|) (k : ℕ) (R : ℝ) (f : ℝ → ℝ) :
    part q k R f ≤ absMass k R f := by
  apply lintegral_mono
  intro x
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hq (diff f (coord R x)))) _

lemma finite_abs (hp : primitivePair f p h) (hR : 0 < R) (k : ℕ) :
    absMass k R f < ⊤ := by
  cases k with
  | zero => rw [absMass_zero hR];exact ENNReal.ofReal_lt_top
  | succ k => exact (absMass_decay k hp hR).trans_lt ENNReal.ofReal_lt_top

lemma finite_part (hq : ∀ y, q y ≤ |y|) (hp : primitivePair f p h) (hR : 0 < R) (k : ℕ) :
    part q k R f < ⊤ := (part_le hq _ _ _).trans_lt (finite_abs hp hR k)

theorem part_step (k : ℕ) (R : ℝ) (hm : Measurable f) (hq : Measurable q) :
    ENNReal.ofReal R * part q (k+1) R f =
      ∫⁻ a in Ioo 0 R, part q k (R-a) (stepDiff a f) := by
  have hs : symmetric (fun x : Fin (k+2) → ℝ => ENNReal.ofReal (q (diff f x))) := by
    intro e x
    dsimp only
    rw [diff_reindex e x f]
  have h := rank_recurrence R (F := fun x : Fin (k+2) → ℝ => ENNReal.ofReal (q (diff f x)))
    (ENNReal.measurable_ofReal.comp (hq.comp (diff_measurable hm))) hs
  simpa only [part, diff_cons] using h

theorem part_zero (hR : 0 < R) (q f : ℝ → ℝ) :
    part q 0 R f = ENNReal.ofReal (1/R) * ENNReal.ofReal (q (f 0-f R)) := by
  have hs : simplex 0 R = Set.univ := by
    ext u
    simp [simplex,hR]
  have hc (u : Fin 0 → ℝ) : coord R u 0 = R := by
    change coord R u (Fin.last 0) = R
    rw [coord,Fin.snoc_last]
    simp
  have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
  simp [part,rankMass,slice,hs,divided,diff_single,hc,hv]

#print axioms finite_part
#print axioms part_step
#print axioms part_zero

end ZwsAudit.Moment
end
