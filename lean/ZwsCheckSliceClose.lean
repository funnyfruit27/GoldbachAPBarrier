import ZwsCheckSliceCentral

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

lemma log_double (hm : 0 < m) (hr : 0 < r) (h : r ≤ 2*m) :
    log r ≤ log 2 + log m := by
  have h1 : 0 < (m:ℝ) := by positivity
  rw [← log_mul (by norm_num) h1.ne']
  exact log_le_log (by positivity) (by exact_mod_cast h)

lemma diff_log (hm : 1 < (m:ℝ)) (hr : 1 < (r:ℝ)) (h : r ≤ 2*m)
    (hD : 1 ≤ D) (hq : 0 < q) (hu : q ≤ r)
    (hpq : Grid.slot D a = Grid.slot D q)
    (he : 1 + log 2 < ε*log m) :
    log a / log m - log q / log r < ε := by
  have hD' := zero_lt_one.trans_le hD
  have h1 : log a < log q + 1 :=
    (Grid.slot_close hD' hpq).trans_le (add_le_add_right (div_le_one_of_le₀ hD hD'.le) _)
  have h2 : log q / log r ≤ 1 :=
    div_le_one_of_le₀ (log_le_log (by positivity) (by exact_mod_cast hu)) (log_pos hr).le
  have h3 : 0 ≤ log q / log r :=
    div_nonneg (Real.log_natCast_nonneg _) (log_pos hr).le
  have h4 := mul_le_mul_of_nonneg_left (log_double (m:=m) (r:=r) (by exact_mod_cast
    (show (0:ℝ) < m by linarith)) (by omega) h) h3
  have h5 := mul_le_mul_of_nonneg_right h2 (log_nonneg (by norm_num : (1:ℝ)≤2))
  rw [div_mul_cancel₀ _ (log_pos hr).ne'] at h4
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (log_pos hm)]
  linarith only [h1,h4,h5,he]

lemma raw_cube (hx : 4 ≤ x) (hp : primes v) (hm : num v ∈ Ioc (x/2) x) :
    coords (base v) (num v) ∈ Set.Icc (0:Fin k → ℝ) 1 := by
  have hm' : 1 < (num v:ℝ) := by
    have := mem_Ioc.mp hm
    exact_mod_cast (by omega : 1 < num v)
  refine ⟨fun i => div_nonneg (Real.log_natCast_nonneg _) (log_pos hm').le,fun i => ?_⟩
  have hu : v i.castSucc ≤ num v := Nat.le_of_dvd (num_pos hp) (dvd_prod_of_mem _ (mem_univ _))
  exact div_le_one_of_le₀ (log_le_log (by exact_mod_cast (hp i.castSucc).pos)
    (by exact_mod_cast hu)) (log_pos hm').le

lemma close_one (hx : 4 ≤ x) (hε : 0 < ε) (hD : 1 ≤ D) (hp : primes v) (hq : primes z)
    (hm : num v ∈ Ioc (x/2) x) (hr : num z ∈ Ioc (x/2) x)
    (h : Grid.key D v = Grid.key D z) (he : 1 + log 2 < ε*(log x-log 2))
    (i : Fin k) :
    coords (base v) (num v) i - coords (base z) (num z) i < ε := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  obtain ⟨h3,h4⟩ := mem_Ioc.mp hr
  have hr' := Nat.le_of_dvd (num_pos hq) (dvd_prod_of_mem z (mem_univ i.castSucc))
  apply diff_log (by exact_mod_cast (show 1 < num v by omega))
    (by exact_mod_cast (show 1 < num z by omega)) (by omega) hD (hq i.castSucc).pos hr'
    (congrFun h i.castSucc)
  exact he.trans_le (mul_le_mul_of_nonneg_left (by
    linarith only [log_double (num_pos hp) (by omega : 0<x) (by omega)]) hε.le)

theorem close_coords (hc : Continuous F) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ D : ℝ, 1 ≤ D → ∀ v z : Fin (k+1) → ℕ, primes v → primes z →
      num v ∈ Ioc (x/2) x → num z ∈ Ioc (x/2) x → Grid.key D v = Grid.key D z →
      F (coords (base v) (num v)) ≤ F (coords (base z) (num z)) + ε := by
  have hu := (isCompact_Icc (a:=(0:Fin k → ℝ)) (b:=1)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨η,hη,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  have hh := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop ((1+log 2)/η + log 2))
  filter_upwards [eventually_ge_atTop 4,hh] with x hx hx' D hD v z hp hq hm hr h
  have hb : 1 + log 2 < η*(log x-log 2) := by
    rw [mul_comm,← div_lt_iff₀ hη]
    exact lt_sub_iff_add_lt.mpr hx'
  have hd : dist (coords (base v) (num v)) (coords (base z) (num z)) < η := by
    apply (dist_pi_lt_iff hη).mpr
    intro i
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [close_one hx hη hD hq hp hr hm h.symm hb i],
      close_one hx hη hD hp hq hm hr h hb i⟩
  have hv := hδ _ (raw_cube hx hp hm) _ (raw_cube hx hq hr) hd
  rw [Real.dist_eq,abs_lt] at hv
  linarith only [hv.2]

#print axioms close_coords

end ZwsAudit.Slice
end
