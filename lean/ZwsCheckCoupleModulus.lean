import ZwsCheckOffsetMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Couple
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding depth
open ZwsAudit.Balance hiding active
open ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Offset

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure ModOK (n d : ℕ) : Prop where
  pos : 0 < d
  size : (d:ℝ) ≤ (n:ℝ)^(499/1000:ℝ)
  free : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ depth n → d.Coprime q
  low : 1 ≤ (d:ℝ)*localMass n d
  high : (d:ℝ)*localMass n d ≤ 1+cost

def linked (n r s : ℕ) : Prop :=
  r ≠ s ∧ ((r*s:ℕ):ℝ) ≤ (n:ℝ)^(499/1000:ℝ)

lemma per_prime (hr : r ∈ active n) :
    1 ≤ (r:ℝ)*localMass n r ∧ (r:ℝ)*localMass n r = Cap.scale r := by
  obtain ⟨hp,_,_,hd⟩ := Cap.in_factors.mp hr
  have ht : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [mass_prime _ hp,ite_eq_right (hp.coprime_iff_not_dvd.mp hd.symm)]
  constructor
  · rw [← div_eq_mul_inv,le_div_iff₀ ht]
    linarith
  · rw [Cap.scale_single hp]
    field_simp
    ring

lemma prime_free (hn : 1 ≤ n) (hr : r ∈ active n)
    (hq : 1 ≤ q) (h : (q:ℝ) ≤ depth n) : r.Coprime q := by
  refine (Cap.in_factors.mp hr).1.coprime_iff_not_dvd.mpr fun hd => ?_
  exact (depth_small hn hr).not_ge ((show (r:ℝ) ≤ q by exact_mod_cast Nat.le_of_dvd hq hd).trans h)

theorem pair_ready :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ active n, ∀ s ∈ active n, linked n r s → ModOK n (r*s) := by
  filter_upwards [eventually_ge_atTop 1,Cap.scale_at_large
    (show 0 < cost/3 from by have := cost_pos;positivity)
    (by norm_num : (0:ℝ)<17/100) (499/1000)]
    with n hn hb r hr s hs hp
  have pr := (Cap.in_factors.mp hr).1
  have ps := (Cap.in_factors.mp hs).1
  have hc := (Nat.coprime_primes pr ps).mpr hp.1
  have h1 := per_prime hr
  have h2 := per_prime hs
  have hv : ((r*s:ℕ):ℝ)*localMass n (r*s) =
      ((r:ℝ)*localMass n r)*((s:ℝ)*localMass n s) := by
    rw [Nat.cast_mul,mass_mult n hc];ring
  refine ⟨Nat.mul_pos pr.pos ps.pos,hp.2,?_,?_,?_⟩
  · exact fun q hq h => Nat.Coprime.mul_left (prime_free hn hr hq h) (prime_free hn hs hq h)
  · rw [hv]
    exact one_le_mul_of_one_le_of_one_le h1.1 h2.1
  rw [hv]
  have hu : 0 ≤ 1+cost/3 := by norm_num [cost]
  exact (mul_le_mul (h1.2.le.trans (hb r hr)) (h2.2.le.trans (hb s hs))
    (zero_le_one.trans h2.1) hu).trans (by norm_num [cost])

#print axioms pair_ready
#print axioms per_prime

end ZwsAudit.Couple
end
