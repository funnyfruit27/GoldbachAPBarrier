import ZwsCheckShellRecombine

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma rim_sub (hn : 1 ≤ n) : rim n ⊆ Offset.far n := by
  refine Subset.trans ?_ (Quarter.rim_sub hn)
  intro r hr
  obtain ⟨hm,he⟩ := mem_sdiff.mp hr
  refine mem_sdiff.mpr ⟨hm,fun hx => he ?_⟩
  obtain ⟨hp,hu,hv,hc⟩ := Cap.in_factors.mp hx
  exact Cap.in_factors.mpr ⟨hp,hu,hv.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num [edge,gap])),hc⟩

lemma inside_strip (hn : 1 ≤ n) : rim n ⊆ strip n := by
  intro r hr
  obtain ⟨hm,he⟩ := mem_sdiff.mp hr
  obtain ⟨hp,hu,hv,hc⟩ := Cap.in_factors.mp hm
  exact Cap.in_factors.mpr ⟨hp,lt_of_not_ge (fun hu' => he (Cap.in_factors.mpr ⟨hp,hu,hu',hc⟩)),
    hv.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by norm_num [lowerEnd,gap])),hc⟩

lemma rim_price (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∑ r ∈ rim n, income n r) ≤ 1/10000 * bench n := by
  filter_upwards [far_income hg,strip_sum,eventually_ge_atTop 72] with n hf ht hn ev
  have hs := rim_sub (by omega : 1 ≤ n)
  have hsub : rim n ⊆ Anchor.bases n :=
    hs.trans (Subset.trans sdiff_subset (filter_subset _ _))
  have h1 : (∑ r ∈ rim n, income n r) ≤ 161/10 * bench n * Anchor.harmonic (rim n) := by
    apply scaled_income hsub
    intro r hr
    apply hf ev r (hsub hr)
    have hx := (Cap.in_factors.mp (Offset.far_range n (hs hr))).2.1
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)) hx
  have hb := Hinge.bench_pos hn ev
  have h2 := mul_le_mul_of_nonneg_left ((Anchor.harm_le (inside_strip (by omega : 1 ≤ n))).trans ht) hb.le
  unfold gap at h2
  linarith only [h1,hb,h2]

theorem lower (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      4199/10000 * bench n ≤ Gate.amount n (Gate.genuine n) + activeMass n := by
  filter_upwards [hs,rim_price hg,eventually_ge_atTop 1] with n hh hp hn ev
  have h := (show 21/50 * bench n ≤ Gate.amount n (pool n) from hh ev).trans (full_supply n)
  rw [← sum_sdiff (line_mid hn)] at h
  unfold activeMass
  have h1 := hp ev
  unfold rim at h1
  linarith only [h,h1]

theorem partial_bound (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      4192/10000 * bench n ≤ Gate.amount n (Gate.genuine n) + tailTotal n := by
  filter_upwards [cheap hg,wide,lower hg hs,eventually_ge_atTop 72,logNatTop.eventually (eventually_gt_atTop 0)]
    with n h hw hs' hn hh ev
  have h1 := rearrange hh hw
  linarith only [h ev,hs' ev,h1,Hinge.bench_pos hn ev]

#print axioms rim_price
#print axioms lower
#print axioms partial_bound

end ZwsAudit.Shell
end
