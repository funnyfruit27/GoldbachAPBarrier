import ZwsCheckOffsetReflect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Anchor
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- The portion of the row set on which the two sieves can run simultaneously. -/
def alerts (n : ℕ) :=
  (active n).filter fun (r : ℕ) => 1/10 * bench n < (r:ℝ) * Anchor.bias n r

def far (n : ℕ) := Anchor.tail n \ active n

lemma active_sub (hn : 1 ≤ n) : active n ⊆ Anchor.tail n := by
  intro r hr
  obtain ⟨hp,h1,h2,hd⟩ := Cap.in_factors.mp hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine mem_filter.mpr ⟨Cap.in_factors.mpr ⟨hp,?_,?_,hd⟩,h1⟩
  · exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn' (by norm_num)) h1
  exact h2.trans (rpow_le_rpow_of_exponent_le hn' (by norm_num))

lemma active_base (hn : 1 ≤ n) : active n ⊆ bases n :=
  (active_sub hn).trans (filter_subset _ _)

lemma far_range (n : ℕ) : far n ⊆ Cap.factorsAt n (499/1000) (1/2) := by
  intro r hr
  obtain ⟨ht,h⟩ := mem_sdiff.mp hr
  obtain ⟨hr,hs⟩ := mem_filter.mp ht
  obtain ⟨hp,_,hu,hd⟩ := Cap.in_factors.mp hr
  exact Cap.in_factors.mpr ⟨hp,lt_of_not_ge fun he =>
    h (Cap.in_factors.mpr ⟨hp,hs,he,hd⟩),hu,hd⟩

theorem far_harmonic :
    ∀ᶠ n : ℕ in atTop, Anchor.harmonic (far n) ≤ 201/100000 := by
  filter_upwards [Flip.upper_recip (by norm_num : (0:ℝ)<499/1000)
    (by norm_num : (499/1000:ℝ)≤1/2) (by norm_num : (0:ℝ)<1/1000000)] with n h
  refine (harm_le (far_range n)).trans (h.trans ?_)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(1/2)/(499/1000))]

theorem signed_main (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
    Gate.drift n ≤ 807/5000 * bench n + ∑ r ∈ active n, Anchor.bias n r := by
  filter_upwards [every_bound hg,low_edge hg,far_harmonic,eventually_ge_atTop 72]
    with n hu he hf hn ev
  have hb := Hinge.bench_pos hn ev
  have hs : far n ⊆ bases n := Subset.trans sdiff_subset (filter_subset _ _)
  have hp (V : Finset ℕ) : ∑ r ∈ V, Anchor.bias n r ≤ ∑ r ∈ V, Anchor.gain n r :=
    sum_le_sum fun _ _ => le_max_right _ _
  have hz := (hp (far n)).trans (scaled_sum hs fun r hr => hu ev r (hs hr))
  have hspl : ∑ r ∈ bases n, Anchor.bias n r = (∑ r ∈ edge n, Anchor.bias n r) +
      ((∑ r ∈ far n, Anchor.bias n r) + ∑ r ∈ active n, Anchor.bias n r) := by
    rw [far,sum_sdiff (active_sub (by omega : 1 ≤ n))]
    simpa only [edge,Anchor.tail,not_le] using (sum_filter_add_sum_filter_not (bases n)
      (fun (r:ℕ) => (r:ℝ) ≤ (n:ℝ)^(17/100:ℝ)) (Anchor.bias n)).symm
  have hx := split_active (by omega : 8 ≤ n) ev
  rw [hspl] at hx
  linarith only [hx,hz,(hp (edge n)).trans (he ev),
    mul_le_mul_of_nonneg_left hf hb.le,hb]

theorem signed_focus (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
    Gate.drift n ≤ 1357/5000 * bench n + ∑ r ∈ alerts n, Anchor.bias n r := by
  filter_upwards [signed_main hg,harmonic_bound,eventually_ge_atTop 72] with n h1 ht hn ev
  have hv : alerts n ⊆ active n := filter_subset _ _
  have hb := Hinge.bench_pos hn ev
  have hs : active n \ alerts n ⊆ bases n := Subset.trans sdiff_subset (active_base (by omega))
  have hh : ∀ r ∈ active n \ alerts n, (r:ℝ)*Anchor.gain n r ≤ 1/10 * bench n := by
    intro r hr
    obtain ⟨hr',hr''⟩ := mem_sdiff.mp hr
    have h5 : (r:ℝ)*Anchor.bias n r ≤ 1/10 * bench n :=
      le_of_not_gt fun h => hr'' (mem_filter.mpr ⟨hr',h⟩)
    rw [Anchor.gain,mul_max_of_nonneg _ _ (Nat.cast_nonneg r),mul_zero]
    exact max_le (by positivity) h5
  have hl := h1 ev
  rw [← sum_sdiff hv] at hl
  have hu := (sum_le_sum (s:=active n \ alerts n)
    (fun r _ => (show Anchor.bias n r ≤ Anchor.gain n r from le_max_right _ _))).trans (scaled_sum hs hh)
  linarith only [hu,hl,mul_le_mul_of_nonneg_left ((harm_le hs).trans ht.1) hb.le]

#print axioms far_harmonic
#print axioms signed_main
#print axioms signed_focus

end ZwsAudit.Offset
end
