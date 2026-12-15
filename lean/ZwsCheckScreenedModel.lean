import ZwsCheckScreenedCut
import ZwsCheckScreenedPairs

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

def pairs (n : ℕ) := (ambient n) ×ˢ (ambient n)
def totalMass (n : ℕ) := ∑ r ∈ ambient n, localMass n r
def price (n : ℕ) :=
    (∑ r ∈ ambient n, localMass n r * taper n (coordinate n r)) +
    (∑ p ∈ pairs n, pairWeight n p * taper n (location n p))

def allow (n : ℕ) (t : ℝ) := max 0 (taper n t)
def reserve (n : ℕ) :=
    (∑ r ∈ ambient n, localMass n r * allow n (coordinate n r)) +
    (∑ p ∈ pairs n, pairWeight n p * allow n (location n p))

lemma ambient_bound :
    ∀ᶠ n : ℕ in atTop, Anchor.harmonic (ambient n) ≤ 11/10 ∧
      0 ≤ totalMass n ∧ totalMass n ≤ 6/5 := by
  filter_upwards [eventually_ge_atTop 1, Anchor.harmonic_bound, mass_control] with n hn ha hm
  have h1 := (Anchor.harm_le (Offset.active_base hn)).trans ha.1
  refine ⟨h1, sum_nonneg fun r hr => (hm r hr).1,
    (sum_le_sum (fun r hr => (hm r hr).2)).trans ?_⟩
  rw [← mul_sum]
  change (1+1/1000)*Anchor.harmonic (ambient n) ≤ 6/5
  change Anchor.harmonic (ambient n) ≤ _ at h1
  linarith only [h1]

lemma pairs_sum (n : ℕ) : ∑ p ∈ pairs n, pairWeight n p = totalMass n ^ 2 := by
  rw [pairs,sum_product,totalMass,sq]
  simp only [pairWeight,← mul_sum,← sum_mul]

lemma box_sum (n : ℕ) (u v : ℝ) :
    ∑ p ∈ pairs n, pairWeight n p * box u v (location n p) =
    ∑ p ∈ bandSet n u v, pairWeight n p := by
  rw [bandSet,sum_filter]
  unfold pairs location box
  refine sum_congr rfl fun p _ => ?_
  split <;> simp

lemma reserve_upper (hn : 2 ≤ n) (ev : Even n) (hl : 0 < Real.log n)
    (hd : δ ≤ 1/10000) (hc : 1 ≤ C)
    (hC : ∀ z : ℝ, |Hinge.average n z| ≤ C*sigma n)
    (ha : ∀ z : ℝ, δ ≤ z → |Hinge.average n z - sigma n| ≤ tiny*sigma n)
    (hm : ∀ r ∈ ambient n, 0 ≤ localMass n r) :
    reserve n ≤ sigma n * (2*tiny*(totalMass n + totalMass n ^ 2)
      + (∑ p ∈ bandSet n left right, pairWeight n p)
      + 2*C * (∑ p ∈ bandSet n (left-δ) left, pairWeight n p)
      + 2*C * (∑ p ∈ bandSet n (right-δ) right, pairWeight n p)) := by
  have h1 : (∑ r ∈ ambient n, localMass n r * allow n (coordinate n r)) ≤
      (∑ r ∈ ambient n, localMass n r * (sigma n * (2*tiny))) := by
    have hs := zero_le_one.trans (sigma_ge hn ev)
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
      (max_le (mul_nonneg hs (mul_nonneg (by norm_num) tiny_pos.le)) (plateau ha ?_)) (hm r hr)
    linarith only [hd,(ambient_spec hl hr).2.2.1,show left = 4995/10000 from rfl]
  have h2 : (∑ p ∈ pairs n, pairWeight n p * allow n (location n p)) ≤
      ∑ p ∈ pairs n, sigma n * (2*tiny*pairWeight n p
        + pairWeight n p * box left right (location n p)
        + 2*C * (pairWeight n p * box (left-δ) left (location n p))
        + 2*C * (pairWeight n p * box (right-δ) right (location n p))) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hr,hs⟩ := mem_product.mp hp
    have h3 := taper_majorant hn ev ha hc hC (location n p)
    have h4 := zero_le_one.trans (sigma_ge hn ev)
    have h5 := zero_le_one.trans hc
    have h6 := tiny_pos
    have b1 := box_nonneg left right (location n p)
    have b2 := box_nonneg (left-δ) left (location n p)
    have b3 := box_nonneg (right-δ) right (location n p)
    exact (mul_le_mul_of_nonneg_left (max_le (by positivity) h3)
      (pair_nonneg hr hs)).trans_eq (by ring)
  rw [← sum_mul] at h1
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,box_sum,box_sum,box_sum,pairs_sum] at h2
  exact (add_le_add h1 h2).trans_eq (by unfold totalMass;ring)

#print axioms ambient_bound
#print axioms pairs_sum
#print axioms box_sum
#print axioms reserve_upper

theorem reserve_bound (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → reserve n ≤ sigma n * (270/100 * width) := by
  obtain ⟨C,hc,hC⟩ := envelope_all hg
  have hc0 := zero_lt_one.trans_le hc
  let δ := width/(5000*C)
  have hd : 0 < δ := div_pos width_pos (by positivity)
  have hd' : δ ≤ 1/10000 := by
    unfold δ
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 5000*C),width_exact]
    linarith only [hc]
  have hdc : C*δ = width/5000 := by unfold δ;field_simp
  have hab : left < right := by norm_num [left,right]
  have h1 : 4994/10000 ≤ left - δ := by unfold left;linarith only [hd']
  have h2 : 4994/10000 ≤ right - δ := by unfold right;linarith only [hd']
  filter_upwards [eventually_ge_atTop 2,logNatTop.eventually (eventually_gt_atTop 0),ambient_bound,
    mass_control,away hg hd tiny_pos,eligible_strip (by norm_num [left]) le_rfl hab,
    eligible_strip h1 hab.le (sub_lt_self _ hd),eligible_strip h2 le_rfl (sub_lt_self _ hd)]
    with n hn hl hm hm' ha hf hg1 hg2 ev
  refine (reserve_upper hn ev hl hd' hc (hC n hn ev) (ha ev)
    (fun r hr => (hm' r hr).1)).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (sigma_ge hn ev)))
  have hm2 := pow_le_pow_left₀ hm.2.1 hm.2.2 2
  change _ ≤ 268/100*width at hf
  rw [sub_sub_cancel] at hg1 hg2
  have hw := mul_le_mul_of_nonneg_left (add_le_add hm.2.2 hm2) (mul_nonneg (by norm_num) tiny_pos.le : 0 ≤ 2*tiny)
  unfold tiny at hw ⊢
  linarith only [hw, hf, mul_le_mul_of_nonneg_left hg1 hc0.le,
    mul_le_mul_of_nonneg_left hg2 hc0.le,hdc,width_pos]

#print axioms reserve_bound

theorem budget (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → price n ≤ sigma n * (270/100 * width) := by
  filter_upwards [reserve_bound hg,mass_control] with n hb hm ev
  refine le_trans (add_le_add (sum_le_sum ?_) (sum_le_sum ?_)) (hb ev)
  · exact fun r hr => mul_le_mul_of_nonneg_left (le_max_right _ _) (hm r hr).1
  intro p hp
  obtain ⟨hr,hs⟩ := mem_product.mp hp
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pair_nonneg hr hs)

#print axioms budget

end ZwsAudit.Screened
end
