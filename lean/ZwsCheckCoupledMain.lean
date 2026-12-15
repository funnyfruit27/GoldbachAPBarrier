import ZwsCheckCoupledCriteria

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma live {F : Tiles} (hn : 0 < collect n L F) :
    ∃ w ∈ F, L < recoveryValue n w.1 w.2 := by
  by_contra! hf
  have he : collect n L F = 0 :=
    sum_eq_zero (fun w hw => max_eq_left (sub_nonpos.mpr (hf w hw)))
  exact hn.ne' he

lemma gain_tile {D : ℝ} (hd : 0 ≤ D) {F : Tiles} (hn : 1 ≤ n)
    (hf : lawful n F) (ht : Fits n C) (hu : 0 < collect n (C+D) F) :
    collect n (C+D) F + D ≤ n * centralMass n := by
  obtain ⟨w,hw,h1⟩ := live hu
  let rest (v : ℕ × ℕ) := exactPairs n v.1 v.2 - positive n (C+D) v
  have hs (v) (hv : v ∈ F) : 0 ≤ rest v := by
    unfold rest
    rw [sub_nonneg,positive]
    refine max_le ?_ ?_
    · rw [half_character]
      exact sum_nonneg fun _ _ => pair_nn _ _
    linarith only [hd,(abs_le.mp (ht _ _ (hf.1 v hv))).1]
  have he : D ≤ rest w := by
    unfold rest positive
    rw [max_eq_right (sub_nonneg.mpr h1.le)]
    linarith only [(abs_le.mp (ht _ _ (hf.1 w hw))).1]
  have h2 := he.trans (single_le_sum hs hw)
  unfold rest at h2
  rw [sum_sub_distrib] at h2
  unfold collect
  linarith only [h2,joint_pairs hn hf]

theorem to_actual (g : Global) (h : Remaining) : Quint.Actual := by
  obtain ⟨C,hC,he⟩ := compare_all g
  intro D hD
  filter_upwards [he,h (C+D) (by positivity),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop 1)] with n ha hb hn hl ev hg
  obtain ⟨F,hf,h1⟩ := hb ev hg
  have hh : 0 < limitMass n := lt_of_lt_of_le
    (by
      have := Sieve.positive_mass
      have h0 : 0 < log n := by linarith
      positivity)
    (Quint.lower hn hl ev)
  have h2 : asymPrice (C+D) n = asymPrice C n + asymPrice D n := by unfold asymPrice;ring
  rw [h2] at h1
  have h3 := gain_tile (D:=asymPrice D n) (C:=asymPrice C n) (by unfold asymPrice; positivity)
    (by omega : 1 ≤ n) hf ha (hh.trans h1)
  rw [limitMass] at h1
  change asymPrice D n < n * (centralMass n - ZwsAudit.threshold n)
  linarith only [h1,h3]

theorem strength (g : Global) : Remaining ↔ Quint.Actual :=
  ⟨to_actual g,fun h => all_of_whole (of_actual g h)⟩

theorem whole_iff (g : Global) : Remaining ↔ Whole :=
  ⟨fun h => of_actual g (to_actual g h),all_of_whole⟩

#print axioms gain_tile
#print axioms to_actual
#print axioms strength
#print axioms whole_iff

end ZwsAudit.Coupled
end
