import ZwsCheckShellRange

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

lemma level_error (K : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^upperEnd * (log n * (K*apErr n)) ≤ ε*(n:ℝ)/18 := by
  filter_upwards [eventually_ge_atTop 1,Hinge.slow (18*K/ε) 3
    gap_pos] with n hn hh
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hh
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)^(upperEnd+1/2) by positivity)
  rw [← mul_assoc _ ((n:ℝ)^(gap:ℝ)) ε,← Real.rpow_add hn1,show upperEnd+1/2+gap=1 by norm_num [upperEnd,gap],
    Real.rpow_one,Real.rpow_add hn1,← Real.sqrt_eq_rpow] at h
  unfold apErr
  linarith only [h]

lemma shift_norm (hn : 2 ≤ n) (ev : Even n)
    (hw : Window n (n/2) (5*n/8))
    (hs : |Hinge.average n Z - sigma n| ≤ ε/4 * sigma n)
    (hr : r ∈ line n)
    (hm : localMass n r ≤ (1+1/1000)*(r:ℝ)⁻¹) :
    |(r:ℝ)*(expected (n/2) (5*n/8) * (localMass n r * Hinge.average n Z)) -
      (r:ℝ)*localMass n r * bench n| ≤ ε*bench n/2 := by
  have hp : (0:ℝ) < r := by exact_mod_cast (Cap.in_factors.mp hr).1.pos
  have hd : 0 ≤ expected (n/2) (5*n/8) := (expected_range hw).1
  have hh := (per_prime hr).1
  have h1 : (r:ℝ) * localMass n r ≤ 2 := by
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm] at hm
    linarith only [hm]
  have hs' := zero_le_one.trans (sigma_ge hn ev)
  have h0 := zero_le_one.trans hh
  rw [bench,show (r:ℝ)*(expected (n/2) (5*n/8) * (localMass n r * Hinge.average n Z)) -
      r*localMass n r * (expected (n/2) (5*n/8)*sigma n) =
      r*localMass n r * expected (n/2) (5*n/8)*(Hinge.average n Z-sigma n) by ring,
      abs_mul,abs_of_nonneg (mul_nonneg h0 hd)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 hd) hs (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem uniform_value (hg : Global) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ line n, ∀ z : ℝ, δ ≤ z →
    coordinate n r + z ≤ upperEnd →
    |(r:ℝ)*channel n (n/2) (5*n/8) r z - r*localMass n r*bench n| ≤ ε*bench n := by
  obtain ⟨K,hK,h⟩ := Balance.rows hg
  filter_upwards [eventually_ge_atTop 72,whole_window,level_error K he,
    mass_control,away hg hd (show 0 < ε/4 by positivity)]
      with n hn hw ht hm ha ev r hr z hz hb
  have hw' := (hw ev).1
  have hp : (0:ℝ) < r := by exact_mod_cast (Cap.in_factors.mp hr).1.pos
  have hi := channel_error hw' (h hw') (show 0 ≤ K * apErr n by unfold apErr;positivity) hb hr
  have h1 := mul_le_mul_of_nonneg_left hi hp.le
  rw [mul_inv_cancel_left₀ hp.ne'] at h1
  have hex (x : ℝ) : (r:ℝ)*|x| = |(r:ℝ)*x| := by rw [abs_mul,abs_of_pos hp]
  rw [hex,mul_sub] at h1
  have h2 := shift_norm (by omega) ev hw' (ha ev z hz) hr (hm _ hr).2
  have h3 := mul_le_mul_of_nonneg_left (Hinge.size_budget hn ev) he.le
  obtain ⟨h4,h5⟩ := abs_le.mp h1
  obtain ⟨h6,h7⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith only [h3,h4,h5,h6,h7,ht]

#print axioms level_error
#print axioms shift_norm
#print axioms uniform_value

def Permitted (n r : ℕ) (δ α β : ℝ) : Prop :=
  δ ≤ α ∧ δ ≤ β-α ∧ coordinate n r + β ≤ upperEnd

theorem price_eq (hw : Window n (n/2) (5*n/8)) (hr : r ∈ line n)
    (hh : α < β) (hb : coordinate n r + β ≤ upperEnd) :
    price n r α β =
    (channel n (n/2) (5*n/8) r β - channel n (n/2) (5*n/8) r α)/(β-α) := by
  rw [price,channel_eq hw hr hb,channel_eq hw hr (show coordinate n r + α ≤ upperEnd by linarith),
    ← sum_sub_distrib,sum_div,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [psi_eq]
  split <;> ring

theorem uniform_test (hg : Global) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ line n, ∀ α β : ℝ, Permitted n r δ α β →
      |(r:ℝ) * price n r α β| ≤ ε * bench n := by
  filter_upwards [uniform_value hg hd (show 0 < ε*δ/2 by positivity),
    whole_window,eventually_ge_atTop 72] with n h hw hn ev r hr α β hp
  obtain ⟨ha,hh,hb⟩ := hp
  have h1 := h ev r hr β (by linarith only [hd,ha,hh]) hb
  have h2 := h ev r hr α ha (by linarith only [hh,hb,hd])
  have h3 := hd.trans_le hh
  have h4 := mul_le_mul_of_nonneg_left hh (mul_nonneg he.le (Hinge.bench_pos hn ev).le)
  rw [price_eq (hw ev).1 hr (sub_pos.mp h3) hb,← mul_div_assoc,abs_div,abs_of_pos h3,
    div_le_iff₀ h3,abs_le]
  obtain ⟨h5,h6⟩ := abs_le.mp h1
  obtain ⟨h7,h8⟩ := abs_le.mp h2
  constructor <;> linarith only [h4,h5,h6,h7,h8]

#print axioms price_eq
#print axioms uniform_test

end ZwsAudit.Shell
end
