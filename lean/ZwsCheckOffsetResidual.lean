import ZwsCheckOffsetBulk
import ZwsCheckOffsetFloor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem assemble_neg (hn : 72 ≤ n) (ev : Even n) (hr : r ∈ active n)
    (hc : sigma n * massAll n ≤ (1+cost)*massPrime n)
    (hu : log n * massAll n ≤ 250000)
    (ha : |countPr n r - prediction n r| ≤
      2*Sieve.budget 50*prediction n r + depth n * C)
    (hb : |countAll n r - ordinaryPrediction n r| ≤
      2*Sieve.budget 50*ordinaryPrediction n r + depth n * 2)
    (he : (r:ℝ)*log n * (depth n * C + sigma n*(depth n * 2)) ≤ 1/10000 * bench n) :
    -((r:ℝ)*raw n r) ≤ 1/5000 * bench n := by
  have hσ := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
  have hl := Real.log_natCast_nonneg n
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1
    (show 0 ≤ (r:ℝ)*log n by positivity)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2
    (show 0 ≤ (r:ℝ)*log n*sigma n by positivity)
  have h3 := expected_floor hn ev hr hc hu
  unfold prediction at h1
  unfold ordinaryPrediction at h2
  rw [raw]
  linarith only [h1,h2,h3,he]

theorem close (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ active n,
      |(r:ℝ)*raw n r| ≤ 1/5000 * bench n := by
  obtain ⟨K,hK,h⟩ := Balance.rows hg
  have hm : Sieve.budget 50 ≤ 1/2 := allowance.trans (by norm_num)
  filter_upwards [whole_window,eventually_ge_atTop 72,at_cap.eventually (eventually_gt_atTop 1),
    fits,base_upper,lower_density,total_error hK.le,uniform hg]
    with n hw hn hl hf hu hc he ht ev r hr
  have hw' := (hw ev).1
  have hd := depth_small (by omega) hr
  have hp := (Cap.in_factors.mp hr).1
  have he0 : 0 ≤ K*apErr n := by unfold apErr;positivity
  refine abs_le.mpr ⟨?_,ht ev r hr⟩
  rw [neg_le]
  exact assemble_neg hn ev hr (hc ev) hu
    (primes_sieve (m:=50) (L:= log (cap n)) hw' ev (h hw') he0 hp hd
      (hf hw' r hr) hm (Real.log_pos hl) (prime_set n))
    (plain_sieve (m:=50) (L:= log (cap n)) hw' hp hd hm (Real.log_pos hl) (prime_set n))
    (he ev r hr)


theorem aggregate (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ active n,
      ∑ r ∈ U, |Anchor.bias n r - shortfall n r| ≤ 11/50000 * bench n := by
  filter_upwards [close hg,Anchor.harmonic_bound,eventually_ge_atTop 72]
    with n h hf hn ev U hu
  have hh := ((Anchor.harm_le (hu.trans (active_base (by omega)))).trans hf.1)
  have hb := Hinge.bench_pos hn ev
  have h1 : ∀ r ∈ U, |Anchor.bias n r - shortfall n r| ≤ 1/5000 * bench n * (r:ℝ)⁻¹ := by
    intro r hr
    have hp : 0 < (r:ℝ) := by exact_mod_cast (Cap.in_factors.mp (hu hr)).1.pos
    have ht := h ev r (hu hr)
    rw [abs_mul,abs_of_pos hp,Offset.split (by omega) ev] at ht
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact ht
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  unfold Anchor.harmonic at hh
  linarith only [mul_le_mul_of_nonneg_left hh hb.le]

theorem transfer (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ active n,
      |(∑ r ∈ U, Anchor.bias n r) - ∑ r ∈ U, shortfall n r| ≤ 11/50000 * bench n := by
  filter_upwards [aggregate hg] with n h ev U hu
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h ev U hu)

#print axioms close
#print axioms aggregate
#print axioms transfer

end ZwsAudit.Offset
end
