import ZwsCheckOffsetResidual

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem alert_feedback (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ alerts n,
      1/10 * bench n < (r:ℝ) * Anchor.bias n r ∧
      499/5000 * bench n < (r:ℝ) * shortfall n r ∧
      |(r:ℝ) * (Anchor.bias n r - shortfall n r)| ≤ 1/5000 * bench n := by
  filter_upwards [close hg,eventually_ge_atTop 2] with n h hn ev r hr
  obtain ⟨ha,hb⟩ := mem_filter.mp hr
  have hh := h ev r ha
  rw [Offset.split hn ev] at hh
  exact ⟨hb,by linarith only [hb,(abs_le.mp hh).2],hh⟩

theorem direction (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
    Gate.drift n ≤ 8081/50000 * bench n + ∑ r ∈ active n, shortfall n r ∧
    Gate.drift n ≤ 13581/50000 * bench n + ∑ r ∈ alerts n, shortfall n r := by
  filter_upwards [signed_main hg,signed_focus hg,transfer hg] with n h1 h2 ht ev
  have ha := (abs_le.mp (ht ev (active n) (Subset.refl _))).2
  have hb := (abs_le.mp (ht ev (alerts n) (filter_subset _ _))).2
  constructor <;> linarith only [ha,hb,h1 ev,h2 ev]

theorem found (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → 329/1000 * bench n < Gate.drift n →
      1/6 * bench n < ∑ r ∈ active n, shortfall n r ∧
      57/1000 * bench n < ∑ r ∈ alerts n, shortfall n r ∧
      1/280 < Anchor.harmonic (alerts n) ∧
      1/280 * (n:ℝ)^(17/100:ℝ) < ((alerts n).card:ℝ) := by
  filter_upwards [direction hg,signed_focus hg,Anchor.every_bound hg,eventually_ge_atTop 72]
    with n h1 h2 hr hn ev hd
  have hb := Hinge.bench_pos hn ev
  have ht : alerts n ⊆ active n := filter_subset _ _
  have hs := ht.trans (active_base (by omega))
  have hh := Anchor.scaled_sum hs (fun r h => hr ev r (hs h))
  have hv : ∑ r ∈ alerts n, Anchor.bias n r ≤ ∑ r ∈ alerts n, Anchor.gain n r :=
    sum_le_sum fun _ _ => le_max_right _ _
  have hm : 1/280 < Anchor.harmonic (alerts n) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [h2 ev,hh,hv,hd,hb]
  obtain ⟨ha,hu⟩ := h1 ev
  refine ⟨by linarith only [hd,ha,hb],by linarith only [hd,hu,hb],hm,?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rw [mul_comm]
  refine (mul_lt_mul_of_pos_left hm (by positivity)).trans_le ?_
  rw [Anchor.harmonic,mul_sum]
  have he : ∑ _r ∈ alerts n, (1:ℝ) = ((alerts n).card:ℝ) := by simp
  refine le_trans ?_ he.le
  refine sum_le_sum fun r h => ?_
  obtain ⟨hp,h3,_⟩ := Cap.in_factors.mp (ht h)
  have hp' : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  rw [← div_eq_mul_inv,div_le_iff₀ hp',one_mul]
  exact h3.le

#print axioms alert_feedback
#print axioms direction
#print axioms found

end ZwsAudit.Offset
end
