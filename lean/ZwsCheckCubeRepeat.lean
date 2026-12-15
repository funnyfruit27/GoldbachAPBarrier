import ZwsCheckCubeFixed

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem repeated (ht : 0 < T) (hu : T ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ field n,
    (∀ p ∈ U, clean n T (n-p) ∧ ¬Squarefree (n-p)) →
    drift n U ≤ 1/2000 * bench n := by
  filter_upwards [Hinge.slow (36000 * cap T) 2 ht,whole_window,Shell.wide,
    eventually_ge_atTop 72] with n h hw' hd hn ev U hs hr
  have hw := (hw' ev).1
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let u := ⌊(n:ℝ)^T⌋₊
  have hu1 : 1 ≤ u := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn1 ht.le)
  have hu2 : u ≤ n :=
    Nat.floor_le_of_le (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hu)
  have hu3 : 0 < (u:ℝ) := by exact_mod_cast hu1
  have hu4 : (n:ℝ)^T ≤ 2*u := by
    have hh : (n:ℝ)^T < (u:ℝ)+1 := Nat.lt_floor_add_one _
    have : (1:ℝ) ≤ u := by exact_mod_cast hu1
    linarith
  have hc := Hinge.repeated_count hw hs hu1 hu2 (fun p hp =>
    ⟨Nat.floor_lt (by positivity) |>.mpr (hr p hp).1,(hr p hp).2⟩)
  refine (drift_card hw hd ht hs (fun p hp => (hr p hp).1)).trans ?_
  have hh : cap T * log n^2 ≤ (u:ℝ) / 18000 := by linarith only [h,hu4]
  have hc0 := cap_pos T
  refine (mul_le_mul hc hh (by positivity) (by positivity)).trans ?_
  calc
    _ = (n:ℝ)/18000 := by field_simp
    _ ≤ _ := by linarith only [Hinge.size_budget hn ev]

#print axioms repeated

end ZwsAudit.Cube
end
