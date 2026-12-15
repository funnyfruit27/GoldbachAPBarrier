import ZwsCheckMomentRank
import ZwsCheckSliceMain

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open PrimeSimplex ZwsAudit.Slice

def hurt (f : ℝ → ℝ) (k : ℕ) (u : Fin k → ℝ) :=
  max 0 (-diff f (coord 1 u))

lemma hurt_nonneg (f : ℝ → ℝ) (k : ℕ) (u : Fin k → ℝ) : 0 ≤ hurt f k u := le_max_left _ _

theorem hurt_cont (hf : Continuous f) (k : ℕ) : Continuous (hurt f k) := by
  have hc : Continuous (coord (k:=k) 1) := continuous_pi (coord_component _)
  unfold hurt diff
  fun_prop

theorem coords_eq (u : Fin k → ℝ) : lift u = coord 1 u := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [coord]
  | cast i => simp [coord]

lemma inner_region (hd : 0 < δ) : region (plain (k:=k) δ) ⊆ simplex k 1 := by
  intro u hu
  have h1 := hd.trans_le (hu.1 (Fin.last k))
  rw [lift_last] at h1
  refine ⟨fun i => ?_,by linarith⟩
  simpa only [lift_cast] using hd.trans_le (hu.1 i.castSucc)

theorem pay (hp : primitivePair f p h) (hd : 0 < δ) (k : ℕ) :
    weightedMass (plain δ) (hurt f k) ≤ (part (fun y => -y) k 1 f).toReal := by
  let V := region (plain (k:=k) δ)
  let J (u : Fin k → ℝ) :=
    hurt f k u * (∏ i, lift u i)⁻¹ / ((k+1).factorial:ℝ)
  have hm : Measurable J := by
    have hy : Continuous (lift (k:=k)) := continuous_pi lift_cont
    have hz := hurt_cont hp.continuous k
    unfold J
    fun_prop
  have hn : ∀ u ∈ V, 0 ≤ J u := by
    intro u hu
    have h0 := hurt_nonneg f k u
    have h1 := Finset.prod_pos (s:=Finset.univ) (fun i _ => hd.trans_le (hu.1 i))
    unfold J
    positivity
  have hh : weightedMass (plain δ) (hurt f k) =
      (∫⁻ u in V, ENNReal.ofReal (J u)).toReal := by
    rw [weightedMass,← integral_div]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem region_closed.measurableSet hn) hm.aestronglyMeasurable
  rw [hh]
  apply ENNReal.toReal_mono (finite_part (fun y => neg_le_abs y) hp zero_lt_one k).ne
  refine le_trans (lintegral_mono_set (inner_region hd)) ?_
  apply le_of_eq
  apply setLIntegral_congr_fun (simplex_measurable k 1)
  intro u hu
  have hprod := Finset.prod_pos (s:=Finset.univ) (fun i _ => coord_pos hu i)
  have he : J u = (1/(((k+1).factorial:ℝ) * ∏ i, coord 1 u i)) *
      max 0 (-diff f (coord 1 u)) := by
    unfold J hurt
    rw [coords_eq]
    ring
  dsimp only
  rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_max,ENNReal.ofReal_zero,
    max_eq_right zero_le,divided]

#print axioms hurt_cont
#print axioms pay

end ZwsAudit.Moment
end
