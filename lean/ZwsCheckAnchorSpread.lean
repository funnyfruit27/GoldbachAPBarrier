import ZwsCheckAnchorHarmonic
import ZwsCheckAnchorSmall
import ZwsCheckAnchorLarge

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Anchor
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Gate ZwsAudit.Zero ZwsAudit.Balance
open ZwsAudit.Cap
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem every_bound (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n,
      (r:ℝ) * gain n r ≤ 161/10 * bench n := by
  filter_upwards [small_bound hg,large_bound hg,eventually_ge_atTop 72] with n h1 h2 hn ev r hr
  rcases le_or_gt (r:ℝ) ((n:ℝ)^(1/3:ℝ)) with h|h
  · exact (h1 ev r hr h).trans (mul_le_mul_of_nonneg_right (by norm_num) (Hinge.bench_pos hn ev).le)
  exact h2 ev r hr h

theorem low_edge (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∑ r ∈ edge n, gain n r) ≤ 129/1000 * bench n := by
  filter_upwards [edge_bound hg,harmonic_bound,eventually_ge_atTop 72] with n h1 h2 hn ev
  have he : edge n ⊆ bases n := filter_subset _ _
  have hb := Hinge.bench_pos hn ev
  refine (scaled_sum he (T:=64/10 * bench n) (fun r hr =>
    h1 ev r (he hr) (mem_filter.mp hr).2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h2.2 hb.le,hb]

theorem decomposition (n : ℕ) :
    ∑ r ∈ bases n, gain n r =
    (∑ r ∈ edge n, gain n r) + ∑ r ∈ tail n, gain n r := by
  unfold edge tail
  simpa only [not_le] using (sum_filter_add_sum_filter_not (bases n)
    (fun (r:ℕ) => (r:ℝ) ≤ (n:ℝ)^(17/100:ℝ)) (gain n)).symm

theorem tail_bound (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∑ r ∈ tail n, gain n r ≤ 11/100 * bench n + 161/10 * bench n * harmonic (high n) := by
  filter_upwards [every_bound hg,harmonic_bound,eventually_ge_atTop 72] with n h1 h2 hn ev
  have ht : tail n ⊆ bases n := filter_subset _ _
  have hu : high n ⊆ tail n := filter_subset _ _
  have hb := Hinge.bench_pos hn ev
  have h3 : (tail n \ high n) ⊆ bases n := Subset.trans sdiff_subset ht
  have h4 : ∀ r ∈ tail n \ high n, (r:ℝ)*gain n r ≤ 1/10 * bench n := by
    intro r hr
    obtain ⟨hr',hr''⟩ := mem_sdiff.mp hr
    have h5 : (r:ℝ)*bias n r ≤ 1/10 * bench n :=
      le_of_not_gt fun h => hr'' (mem_filter.mpr ⟨hr',h⟩)
    rw [gain,mul_max_of_nonneg _ _ (Nat.cast_nonneg r),mul_zero]
    exact max_le (by positivity) h5
  rw [← sum_sdiff hu]
  refine add_le_add ((scaled_sum h3 h4).trans ?_)
    (scaled_sum (Subset.trans hu ht) (fun r hr => h1 ev r (ht (hu hr))))
  linarith only [mul_le_mul_of_nonneg_left ((harm_le h3).trans h2.1) hb.le]

theorem overall (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      drift n ≤ 239/1000 * bench n + 161/10 * bench n * harmonic (high n) := by
  filter_upwards [low_edge hg,tail_bound hg,eventually_ge_atTop 8] with n h1 h2 hn ev
  have h := total_gain hn ev
  rw [decomposition] at h
  linarith only [h,h1 ev,h2 ev]

#print axioms every_bound
#print axioms low_edge
#print axioms decomposition
#print axioms tail_bound
#print axioms overall

end ZwsAudit.Anchor
end
