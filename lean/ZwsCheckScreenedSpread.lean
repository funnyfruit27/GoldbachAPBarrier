import ZwsCheckScreenedSelect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def costly (n : ℕ) := (ambient n).filter (fun (r : ℕ) =>
   1/100 * bench n < (r:ℝ)*whole n r)

lemma all_income (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ r ∈ ambient n, (r:ℝ)*income n r ≤ 161/10 * bench n := by
  filter_upwards [clean_any hg (by norm_num : (0:ℝ)<1/15) (by norm_num)
    (by norm_num : (1/3:ℝ) + 2*(1/15:ℝ) < 1/2) (by norm_num : (1+(1/1000:ℝ))^3/(1/15)+1/20 ≤ 161/10),
    far_income hg,eventually_ge_atTop 1] with n h1 h2 hn ev r hr
  have hs := Offset.active_base hn hr
  exact (le_or_gt (r:ℝ) ((n:ℝ)^(1/3:ℝ))).elim (h1 ev r hs) (h2 ev r hs)

lemma cheap_rows (hn : 72 ≤ n) (ev : Even n)
    (hm : Anchor.harmonic (ambient n) ≤ 11/10) :
    (∑ r ∈ ambient n \ costly n, whole n r) ≤ 11/1000 * bench n := by
  have h : (∑ r ∈ ambient n \ costly n, whole n r) ≤
      1/100 * bench n * Anchor.harmonic (ambient n \ costly n) := by
    rw [Anchor.harmonic,mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hr,hc⟩ := mem_sdiff.mp hr
    have hp : (0:ℝ)<r := by exact_mod_cast (Cap.in_factors.mp hr).1.pos
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact le_of_not_gt fun he => hc (mem_filter.mpr ⟨hr,he⟩)
  have ht := Anchor.harm_le (show ambient n \ costly n ⊆ ambient n from sdiff_subset)
  linarith only [h,mul_le_mul_of_nonneg_left (ht.trans hm) (Hinge.bench_pos hn ev).le]

theorem spread_cost (hg : Global) (hs : Gate.Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → Anchor.harmonic (costly n) ≤ 1/320 →
    1/1000 * bench n < Gate.amount n (Gate.genuine n) := by
  filter_upwards [eventually_ge_atTop 72,whole_window,ambient_bound,
    all_income hg,inequality hg hs,on_subset hg] with n hn hw ha hi hb hsub ev ht
  have hs1 : costly n ⊆ ambient n := filter_subset _ _
  have hs2 := hs1.trans (Offset.active_base (by omega : 1 ≤ n))
  have h1 := scaled_income hs2 (fun r hr => hi ev r (hs1 hr))
  have h2 : (∑ r ∈ ambient n \ costly n, income n r) ≤
      271/100 * bench n + 11/1000 * bench n := by
    refine (sum_le_sum (fun r hr => paid (hw ev).1 (mem_sdiff.mp hr).1)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hsub ev _ sdiff_subset) (cheap_rows hn ev ha.1)
  have h3 := hb ev
  rw [stock,← sum_sdiff hs1] at h3
  have hh := Hinge.bench_pos hn ev
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left ht hh.le,hh]

lemma many_costly (n : ℕ) :
    (n:ℝ)^(17/100:ℝ) * Anchor.harmonic (costly n) ≤ (costly n).card := by
  rw [Anchor.harmonic,mul_sum]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) ?_) (by simp)
  intro r hr
  have h := (Cap.in_factors.mp (mem_filter.mp hr).1).2.1
  have hp : (0:ℝ)<r := lt_of_le_of_lt (by positivity) h
  rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
  exact h.le

#print axioms all_income
#print axioms cheap_rows
#print axioms spread_cost
#print axioms many_costly

end ZwsAudit.Screened
end
