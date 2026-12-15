import ZwsCheckQuarterPool
import ZwsCheckScreenedSpread

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma line_mass :
    ∀ᶠ n : ℕ in atTop, Anchor.harmonic (line n) ≤ 7/10 := by
  filter_upwards [Flip.upper_recip (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ)<1/1000),eventually_ge_atTop 1] with n h hn
  refine (Anchor.harm_le (line_mid hn)).trans (h.trans ?_)
  rw [show (1/2:ℝ)/(1/4)=2 by norm_num]
  linarith only [Real.log_two_lt_d9]

theorem low_sum (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      activeMass n ≤ 35/100 * bench n + 161/10 * bench n * Anchor.harmonic (high n) := by
  filter_upwards [line_mass,all_income hg,eventually_ge_atTop 72] with n hm hc hn ev
  have hs : high n ⊆ line n := filter_subset _ _
  have h1 := in_line (by omega : 1 ≤ n)
  have hp := (hs.trans h1).trans (Offset.active_base (by omega))
  have h2 := scaled_income hp (fun r hr => hc ev _ (h1 (hs hr)))
  have h3 : line n \ high n ⊆ Anchor.bases n :=
    Subset.trans sdiff_subset (h1.trans (Offset.active_base (by omega)))
  have h4 : (∑ r ∈ line n \ high n, income n r) ≤
      1/2 * bench n * Anchor.harmonic (line n \ high n) := by
    apply scaled_income h3
    intro r hr
    obtain ⟨hr,h⟩ := mem_sdiff.mp hr
    exact le_of_not_gt fun he => h (mem_filter.mpr ⟨hr,he⟩)
  have hh := (Anchor.harm_le (show line n \ high n ⊆ line n from sdiff_subset)).trans hm
  rw [activeMass,← sum_sdiff hs]
  linarith only [h2,h4,mul_le_mul_of_nonneg_left hh (Hinge.bench_pos hn ev).le]

lemma floor_rows (n : ℕ) :
    (n:ℝ)^(1/4:ℝ) * Anchor.harmonic (high n) ≤ (high n).card := by
  rw [Anchor.harmonic,mul_sum]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) ?_) (by simp)
  intro r hr
  have h := (Cap.in_factors.mp (mem_filter.mp hr).1).2.1
  have hp : (0:ℝ)<r := lt_of_le_of_lt (by positivity) h
  rw [← div_eq_mul_inv,div_le_iff₀ hp,one_mul]
  exact h.le

theorem spread (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → Gate.amount n (Gate.genuine n) ≤ 1/1000 * bench n →
      1/450 < Anchor.harmonic (high n) ∧
      (n:ℝ)^(1/4:ℝ)/450 < ((high n).card:ℝ) := by
  filter_upwards [lower hg hs,low_sum hg,eventually_ge_atTop 72] with n hb hl hn ev hc
  have hh := Hinge.bench_pos hn ev
  have h1 : 1/450 < Anchor.harmonic (high n) := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith only [hb ev,hl ev,hc,hh]
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0 < n)
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (n:ℝ)^(1/4:ℝ))
  exact ⟨h1,by linarith only [h2,floor_rows n]⟩

#print axioms line_mass
#print axioms low_sum
#print axioms floor_rows
#print axioms spread

end ZwsAudit.Quarter
end
