import ZwsCheckCenterSquares

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {S : ℕ → Finset ℕ} {wt : ℕ → ℕ → ℝ}

def Light (S : ℕ → Finset ℕ) (wt : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∀ p ∈ S n, wt n p ≤ sigma n * log n ^ 2

theorem prime_light : Light Cube.field weights := by
  filter_upwards [eventually_ge_atTop 2] with n hn ev p hp
  have hf := mem_filter.mp hp
  have hu := (mem_Ioc.mp hf.1).2
  have h1 := Real.log_le_log (by exact_mod_cast hf.2.pos : 0 < (p:ℝ))
    (Nat.cast_le.mpr (by omega : p ≤ n))
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg (Real.log n)) (sigma_ge hn ev))
  rw [weights,sq]
  exact mul_le_mul_of_nonneg_left h1 (Real.log_natCast_nonneg n)

theorem repeat_est (h : Budget S wt C) (hw : Light S wt) (ht : 0 < T) (hu : T ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ S n,
      (∀ p ∈ U, clean n T (n-p) ∧ ¬Squarefree (n-p)) →
      (∑ p ∈ U, wt n p * |pulse n (n-p)|) ≤ ε * bench n := by
  let K : ℝ := 2^⌊1/T⌋₊
  have hK : 0 < K := by unfold K;positivity
  filter_upwards [h.2,hw,wide (by norm_num : (0:ℝ)<1),eventually_ge_atTop 72,
    Hinge.slow (18*K/ε) 2 ht] with n hb hl hd hn hx ev U hs hr
  have h0 := (hb ev).1
  have h1 (p : ℕ) (hp : p ∈ U) : p < n := by have := (h0 p (hs hp)).2.1;omega
  have hσ := zero_le_one.trans (sigma_ge (by omega : 2 ≤ n) ev)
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

  have hc := count_square h1 hu1 hu2 (fun p hp =>
    ⟨Nat.floor_lt (by positivity) |>.mpr (hr p hp).1,(hr p hp).2⟩)
  have h2 : K * log n ^ 2 ≤ (u:ℝ)*ε/9 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right hu4 he.le]
  calc
    _ ≤ ∑ _p ∈ U, sigma n * log n ^ 2 * K := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,hu',_⟩ := h0 _ (hs hp)
      have hh := hd p hu'
      have hm := peak_bound n (by have := hh.2.2;omega : 0 < n-p)
        (show midway n (n-p) ≤ 1 by rw [midway];linarith only [hh.2.1])
      have ha := rank_card (by have := hh.2.2;omega : 0<n-p) (Nat.sub_le n p)
        (by omega) ht (hr p hp).1
      exact mul_le_mul (hl ev _ (hs hp)) (hm.trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ha)) (abs_nonneg _) (by positivity)
    _ = U.card * (K * log n^2) * sigma n := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ((n:ℝ)/u * ((u:ℝ)*ε/9)) * sigma n :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc h2 (by positivity) (by positivity)) hσ
    _ = (sigma n * n) * ε / 9 := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (Hinge.sigma_budget hn ev) he.le]

#print axioms prime_light
#print axioms repeat_est

end ZwsAudit.Center
end
