import ZwsCheckMomentMark
import ZwsCheckMomentCharge

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

def projected (K : ℝ × ℝ → ℝ) (k : ℕ) (z : ℝ × (Fin k → ℝ)) :=
  hurt (fun t => K (z.1,t)) k z.2

theorem projected_cont (hK : Continuous K) (k : ℕ) : Continuous (projected K k) := by
  have hc : Continuous (coord (k:=k) 1) := continuous_pi (coord_component _)
  unfold projected hurt AquilaSpline.diff
  fun_prop

lemma at_one (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, K (1,t) = f t) (hu : u ∈ simplex k 1) :
    projected K k (1,u) = hurt f k u := by
  have he : AquilaSpline.diff (fun t => K (1,t)) (coord 1 u) =
      AquilaSpline.diff f (coord 1 u) := by
    apply sum_congr rfl
    intro J _
    have hJ : (∑ i ∈ J, coord 1 u i) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ J)
        (fun i _ _ => (coord_pos hu i).le)).trans_eq (coord_sum 1 u)
    dsimp only
    rw [h1 _ ⟨sum_nonneg fun i _ => (coord_pos hu i).le,hJ⟩]
  exact congrArg (fun r : ℝ => max 0 (-r)) he

theorem drift (hK : Continuous K) (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, K (1,t) = f t)
    (he : 0 < ε) (k : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ Set.Icc (0:ℝ) 1, dist a 1 < η →
      ∀ u ∈ simplex k 1, projected K k (a,u) ≤ hurt f k u + ε := by
  have hu := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:Fin k → ℝ)) (b:=1))).uniformContinuousOn_of_continuous
      (projected_cont hK k).continuousOn
  obtain ⟨η,hη,hc⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨η,hη,fun a ha hd u hu => ?_⟩
  have hs : u ∈ Set.Icc (0:Fin k → ℝ) 1 := by
    refine ⟨fun i => (hu.1 i).le,fun i => ?_⟩
    exact (single_le_sum (f:=u) (fun j _ => (hu.1 j).le) (mem_univ i)).trans hu.2.le
  have hq := hc (a,u) ⟨ha,hs⟩ (1,u) ⟨⟨zero_le_one,le_rfl⟩,hs⟩
    (show dist (a,u) (1,u) < η by rw [Prod.dist_eq,dist_self];exact max_lt hd hη)
  rw [at_one h1 hu,Real.dist_eq,abs_lt] at hq
  linarith only [hq.2]

lemma ratio_close (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n → n ≤ 4*m →
      coordinate n m ∈ Set.Icc (0:ℝ) 1 ∧ dist (coordinate n m) 1 < ε := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop (log 4 / ε))
  filter_upwards [ht,eventually_ge_atTop 2] with n ht hn m hm hh hl
  have hL : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hU : coordinate n m ≤ 1 :=
    div_le_one_of_le₀ (log_le_log (by positivity) (by exact_mod_cast hh)) hL.le
  refine ⟨⟨coordinate_nonneg hL hm,hU⟩,?_⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hU),neg_sub,sub_lt_comm,coordinate,
    lt_div_iff₀ hL]
  have h1 : log n ≤ log 4 + log m := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast hl)
  linarith only [h1,(div_lt_iff₀ he).mp (show log 4 / ε < log n from ht)]

#print axioms drift
#print axioms ratio_close

end ZwsAudit.Moment
end
