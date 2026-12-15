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

lemma every_prime {s : ℕ} (h : survives (teeth n) m) (hs : s.Prime) (hd : s ∣ m) :
    cap n < s := lt_of_not_ge fun hq => h s (teeth_spec.mpr ⟨hq,hs⟩) hd

lemma strict_boundary (hz : 3 ≤ cap n) (h : m ∈ allRows n r) :
    3*n < 8*m := by
  obtain ⟨hl,_,_,hs⟩ := member.mp h
  by_contra! hu
  have h3 := every_prime hs Nat.prime_three (by omega : 3 ∣ m)
  norm_num at h3
  exact h3.not_ge hz

lemma prime_fiber (hn : 1 ≤ n) (ev : Even n) (hr : r ∈ active n)
    (hp : s.Prime) (hrs : r < s) (h1 : 3*n < 8*(r*s)) (h2 : 2*(r*s) < n) :
    r*s ∈ fiber n r := by
  obtain ⟨hr,ha,_,_⟩ := Cap.in_factors.mp hr
  have h : 1 < r*s := hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hc := (Nat.coprime_primes hr hp).mpr hrs.ne
  have he : (r*s).minFac = r := by
    have hm := Nat.minFac_prime h.ne'
    have hd := hm.dvd_mul.mp (Nat.minFac_dvd (r*s))
    rcases hd with hd|hd
    · exact (Nat.prime_dvd_prime_iff_eq hm hr).mp hd
    have hu := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r s)
    rw [(Nat.prime_dvd_prime_iff_eq hm hp).mp hd] at hu
    exact (hrs.not_ge hu).elim
  have hf : (r*s).primeFactorsList = [r,s] := by
    rw [Anchor.partition h,he,Nat.mul_div_cancel_left _ hr.pos,Nat.primeFactorsList_prime hp]
  have hb : (n:ℝ)^(1/6:ℝ) ≤ r :=
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1/6:ℝ) ≤ 17/100 by norm_num)).trans ha.le
  refine mem_filter.mpr ⟨(Gate.mem_panel ev).mpr ⟨h1,h2,
    (Nat.squarefree_mul hc).mpr ⟨hr.prime.squarefree,hp.prime.squarefree⟩,?_,?_⟩,he⟩
  · intro p h
    simp only [hf,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact hb
    · exact hb.trans (Nat.cast_le.mpr hrs.le)
  exact Or.inl (by rw [hf];rfl)

lemma not_near :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ active n, 8*r^2 < 3*n := by
  filter_upwards [Cap.powers_enough (by norm_num : (0:ℝ)<1/500) 8,eventually_gt_atTop 0]
    with n h hn r hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg r) (Cap.in_factors.mp hr).2.2.1 2
  have h2 := mul_le_mul h h1 (sq_nonneg _) (by positivity)
  rw [← rpow_mul_natCast hn'.le,← rpow_add hn',
    show (1/500:ℝ) + 499/1000 * (2:ℕ) = 1 by norm_num,rpow_one] at h2
  exact_mod_cast (by linarith only [hn',h2] : (8:ℝ)*(r:ℝ)^2 < 3*n)

lemma middle_factor (hn : 0 < n) (hr : r ∈ active n) (hs : 1 < s)
    (hm : r*s ≤ n) (hc : ¬s.Prime) : (s.minFac:ℝ) ≤ (n:ℝ)^(83/200:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 := Nat.minFac_sq_le_self (by omega : 0<s) hc
  have h2 : (r:ℝ)*(s.minFac:ℝ)^2 ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left _ h1).trans hm
  have h3 := (mul_le_mul_of_nonneg_right (Cap.in_factors.mp hr).2.1.le
    (sq_nonneg (s.minFac:ℝ))).trans h2
  have h4 : (s.minFac:ℝ)^2 ≤ ((n:ℝ)^(83/200:ℝ))^2 := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hn' (17/100))
    rw [← rpow_mul_natCast hn'.le,← rpow_add hn',
      show (17/100:ℝ) + 83/200 * (2:ℕ) = 1 by norm_num,rpow_one]
    exact h3
  exact le_of_sq_le_sq h4 (by positivity)

theorem composite_support :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ active n, ∀ m ∈ extra n r,
      3*n < 8*m ∧ 2*m < n ∧ (∀ p : ℕ, p.Prime → p ∣ m → cap n < p) ∧
      ∃ s : ℕ, m=r*s ∧ r<s ∧ ¬s.Prime ∧ s.minFac.Prime ∧
      cap n < s.minFac ∧ (s.minFac:ℝ) ≤ (n:ℝ)^(83/200:ℝ) := by
  filter_upwards [at_cap.eventually_ge_atTop 3,not_near,eventually_ge_atTop 1]
    with n hz hw hn ev r hr m hm
  obtain ⟨h,ho⟩ := mem_sdiff.mp hm
  have h1 := strict_boundary hz h
  obtain ⟨_,h2,hd,hs⟩ := member.mp h
  refine ⟨h1,h2,fun p hp hd => every_prime hs hp hd,?_⟩
  obtain ⟨s,rfl⟩ := hd
  have hlt : r < s := by
    have h3 := hw r hr
    by_contra! hu
    have h4 := Nat.mul_le_mul_left r hu
    rw [sq] at h3
    omega
  have hx : ¬s.Prime := fun hp => ho (prime_fiber hn ev hr hp hlt h1 h2)
  have h5 : 1 < s := (Cap.in_factors.mp hr).1.one_lt.trans hlt
  have h6 := Nat.minFac_prime h5.ne'
  exact ⟨s,rfl,hlt,hx,h6,every_prime hs h6 (dvd_trans (Nat.minFac_dvd s) (dvd_mul_left s r)),
    middle_factor hn hr h5 (by omega) hx⟩

#print axioms prime_fiber
#print axioms middle_factor
#print axioms composite_support

end ZwsAudit.Offset
end
