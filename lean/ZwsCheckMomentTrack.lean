import ZwsCheckMomentAdjust

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

def track (n : ℕ) (δ : ℝ) := rough n (n/2) (5*n/8) δ

def totalF (n : ℕ) (δ : ℝ) (g : ℝ → ℝ) := Hinge.total n (track n δ) g

def moebiusF (n : ℕ) (δ : ℝ) (g : ℝ → ℝ) :=
  log n * ∑ p ∈ track n δ, logWeight p * (mob (n-p) * mark n g (n-p))

lemma track_info (hw : Window n (n/2) (5*n/8)) {r : ℕ} (hr : r ∈ track n δ) :
    1 < n-r ∧ n-r ∈ Grid.mid n δ ∧ Squarefree (n-r) ∧ ¬(n-r).Prime ∧ r.Prime ∧ r ≤ n := by
  obtain ⟨ha,hb,hs,hc⟩ := rough_mem.mp hr
  obtain ⟨h1,_,_,h4⟩ := inside hw ha
  have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
  have hn := hw.large
  refine ⟨h1,?_,hs,hc,(Finset.mem_filter.mp ha).2,h4⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    by omega,by omega,hs,fun q hq => ?_⟩
  obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList (by omega : n-r ≠ 0)).mp hq
  exact hb.le.trans (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hpr.two_le hd))

lemma charge_track (hw : Window n (n/2) (5*n/8)) (δ : ℝ) (g : ℝ → ℝ) :
    totalF n δ g - moebiusF n δ g ≤ value n δ (bill n (adjusted g)) := by
  let F := fun m => bill n (adjusted g) m * theta (n-m)
  let A := (track n δ).image (fun p => n-p)
  have hi : ∀ p ∈ track n δ, p ≤ n := fun p hp => (track_info hw hp).2.2.2.2.2
  have hs : A ⊆ Grid.mid n δ := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hm
    exact (track_info hw hr).2.1
  have h0 : ∀ m, 0 ≤ F m := by
    intro m
    refine mul_nonneg (le_max_left _ _) ?_
    unfold theta
    split
    · exact log_natCast_nonneg _
    · exact le_rfl
  rw [totalF,Hinge.total,moebiusF,← mul_sub,← sum_sub_distrib,value]
  apply mul_le_mul_of_nonneg_left _ (log_natCast_nonneg _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) hs (fun m _ _ => h0 m))
  unfold A
  rw [sum_image]
  · apply sum_le_sum
    intro r hr
    obtain ⟨hm,_,hs,hc,hp,he⟩ := track_info hw hr
    unfold F
    rw [← mul_sub,Nat.sub_sub_self he,theta,ite_eq_left hp,mul_comm _ (log r)]
    exact mul_le_mul_of_nonneg_left (pay_gap hm hs hc n g) (log_natCast_nonneg r)
  intro p hp q hq he
  have := hi p hp
  have := hi q hq
  dsimp at he
  omega

theorem priced (g₀ : Global) (hp : primitivePair f p h) (hg : Continuous g)
    (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, 1/2-t = g t-g (1-t)+f t)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      totalF n δ g - moebiusF n δ g ≤ (cost f p + ε)*Zero.bench n := by
  filter_upwards [one_sided_cap g₀ hp (adj_cont hg) (adj_end h1) hd hd' he,whole_window]
    with n h1 h2 ev
  exact (charge_track (h2 ev).1 δ g).trans (h1 ev)

#print axioms charge_track
#print axioms priced

end ZwsAudit.Moment
end
