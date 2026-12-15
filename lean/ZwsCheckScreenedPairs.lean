import ZwsCheckScreenedStrip
import ZwsCheckCoupleModulus

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def pairWeight (n : ℕ) (p : ℕ × ℕ) := localMass n p.1 * localMass n p.2
def baseWeight (p : ℕ × ℕ) := (p.1:ℝ)⁻¹*(p.2:ℝ)⁻¹
def location (n : ℕ) (p : ℕ × ℕ) := coordinate n p.1 + coordinate n p.2

lemma exchange {u v : ℝ} {p : ℕ × ℕ} (h : p ∈ bandSet n u v) :
    p.swap ∈ bandSet n u v := by
  obtain ⟨h1,h2,h3,h4⟩ := in_band.mp h
  exact in_band.mpr ⟨h2,h1,by simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using And.intro h3 h4⟩

lemma symmetric_sum (n : ℕ) (u v : ℝ) :
    ∑ p ∈ bandSet n u v, location n p * baseWeight p =
      2 * ∑ p ∈ bandSet n u v, coordinate n p.2 * baseWeight p := by
  simp only [location,add_mul,sum_add_distrib,two_mul]
  congr 1
  refine sum_bij (fun p _ => p.swap) (fun p h => exchange h) ?_ ?_ ?_
  · exact fun p _ q _ h => by simpa using congrArg Prod.swap h
  · exact fun p hp => ⟨p.swap, exchange hp,Prod.swap_swap p⟩
  · intro p _
    simp only [Prod.snd_swap,Prod.fst_swap,baseWeight,mul_comm]

theorem cheap_strip {u v : ℝ} (hu : 4994/10000 ≤ u) (hv : v ≤ right) (hw : u < v) :
    ∀ᶠ n : ℕ in atTop,
      ∑ p ∈ bandSet n u v, baseWeight p ≤ 267/100*(v-u) := by
  have he : 0 < (v-u)/1000 := div_pos (sub_pos.mpr hw) (by norm_num)
  filter_upwards [log_prime_interval he,strip_mass,logNatTop.eventually
    (eventually_gt_atTop 0)] with n ha hh hl
  have h1 := band_log hl hv (fun r hr => strip_sum hl hu hv hw.le hr he.le ha)
  have h2 : u * (∑ p ∈ bandSet n u v, baseWeight p) ≤
      ∑ p ∈ bandSet n u v, location n p * baseWeight p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (in_band.mp hp).2.2.1.le
      (by unfold baseWeight;positivity)
  rw [symmetric_sum] at h2
  have hp : 0 ≤ ∑ p ∈ bandSet n u v, baseWeight p := by unfold baseWeight;positivity
  have h3 := mul_le_mul_of_nonneg_right hh (show 0 ≤ v-u+(v-u)/1000 by linarith only [hw])
  unfold baseWeight at h2 hp ⊢
  linarith only [h1,h2,h3,hw,mul_le_mul_of_nonneg_right hu hp]

lemma mass_control :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ ambient n,
      0 ≤ localMass n r ∧ localMass n r ≤ (1+1/1000)*(r:ℝ)⁻¹ := by
  filter_upwards [Cap.scale_at_large (by norm_num : (0:ℝ)<1/1000)
    (by norm_num : (0:ℝ)<17/100) (499/1000)] with n h r hr
  obtain ⟨h1,h2⟩ := Couple.per_prime hr
  have hp : 0 < (r:ℝ) := by exact_mod_cast (Cap.in_factors.mp hr).1.pos
  refine ⟨nonneg_of_mul_nonneg_right (zero_le_one.trans h1) hp,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm,h2]
  exact h r hr

lemma pair_nonneg (hr : r ∈ ambient n) (hs : s ∈ ambient n) :
    0 ≤ pairWeight n (r,s) := by
  have h0 (q : ℕ) (hq : q ∈ ambient n) : 0 ≤ localMass n q :=
    nonneg_of_mul_nonneg_right (zero_le_one.trans (Couple.per_prime hq).1)
      (by exact_mod_cast (Cap.in_factors.mp hq).1.pos : (0:ℝ)<q)
  exact mul_nonneg (h0 r hr) (h0 s hs)

theorem eligible_strip {u v : ℝ} (hu : 4994/10000 ≤ u) (hv : v ≤ right) (hw : u < v) :
    ∀ᶠ n : ℕ in atTop,
      ∑ p ∈ bandSet n u v, pairWeight n p ≤ 268/100*(v-u) := by
  filter_upwards [cheap_strip hu hv hw,mass_control] with n h hm
  have h1 (p) (hp : p ∈ bandSet n u v) :
      pairWeight n p ≤ (1+1/1000:ℝ)^2 * baseWeight p := by
    obtain ⟨hr,hs,_⟩ := in_band.mp hp
    have hl := mul_le_mul (hm _ hr).2 (hm _ hs).2 (hm _ hs).1 (by positivity)
    exact hl.trans_eq (by unfold baseWeight;ring)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  linarith only [h,hw]

#print axioms symmetric_sum
#print axioms cheap_strip
#print axioms mass_control
#print axioms eligible_strip

end ZwsAudit.Screened
end
