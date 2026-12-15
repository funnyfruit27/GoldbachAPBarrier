import ZwsCheckShellStrip

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Cap
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma weighted_primes (ht : 0 < T) :
    ∀ᶠ n : ℕ in atTop,
    ∑ q ∈ factorsAt n 0 T, log q / (q:ℝ) ≤ 2 * T * log n := by
  obtain ⟨_,_,C,_,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  filter_upwards [(large_level ht).eventually (eventually_ge_atTop 3),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop (C/T))] with n h1 hn h2
  have h0 (d : ℕ) (hd : 3 ≤ d) : |(∑ p ∈ primesTo d, log p / (p:ℝ)) - log d| ≤ C := by
    refine le_trans (le_of_eq ?_) (h d hd).1
    congr 3
    ext i
    simp only [primesTo,mem_filter]
  have hu := (abs_le.mp (h0 _ h1)).2
  have hx := (log_cap hn (by omega : 1 ≤ level n T)).1
  have hc := (div_le_iff₀ ht).mp h2
  have hs : factorsAt n 0 T ⊆ primesTo (level n T) :=
    (row_subset n 0 T).trans sdiff_subset
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  swap
  · linarith only [hu,hx,hc]
  intro q _ _
  exact div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg _)

lemma bottom_sum :
    ∀ᶠ n : ℕ in atTop,
      ∑ q ∈ bottom n, penalty n q * (q:ℝ)⁻¹ ≤ 2 := by
  filter_upwards [weighted_primes gap_pos,logNatTop.eventually (eventually_gt_atTop 0)]
    with n h hl
  calc
    _ ≤ ∑ q ∈ bottom n, (log q / (q:ℝ)) / (gap*log n) := by
      refine sum_le_sum fun q _ => ?_
      rw [penalty]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans_eq ?_
      unfold coordinate
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ (mul_pos gap_pos hl)]
      simpa only [mul_assoc,bottom] using h

lemma fee_sum :
    ∀ᶠ n : ℕ in atTop, feeSum n ≤ 53 := by
  filter_upwards [bottom_sum,mid_sum,eventually_ge_atTop 1] with n h1 h2 hn
  have h3 : bottom n ⊆ small n := by
    intro q hq
    obtain ⟨hp,hx,hy,hc⟩ := in_factors.mp hq
    exact in_factors.mpr ⟨hp,hx,hy.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num [gap])),hc⟩
  have h4 : small n \ bottom n ⊆ medium n := by
    intro q hq
    obtain ⟨hq,he⟩ := mem_sdiff.mp hq
    obtain ⟨hp,hx,hy,hc⟩ := in_factors.mp hq
    exact in_factors.mpr ⟨hp,lt_of_not_ge fun hl => he (in_factors.mpr ⟨hp,hx,hl,hc⟩),hy,hc⟩
  have h5 : (∑ q ∈ small n \ bottom n, penalty n q * (q:ℝ)⁻¹) ≤ 51 := by
    refine le_trans ?_ ((Anchor.harm_le h4).trans h2)
    exact sum_le_sum fun q _ => mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  rw [feeSum,← sum_sdiff h3]
  linarith only [h1,h5]

#print axioms weighted_primes
#print axioms bottom_sum
#print axioms fee_sum

def tag (n p u t q : ℕ) :=
  if p ∈ paired n (u*q*t) then (log n)^2 * penalty n q else 0
def charge (n p : ℕ) :=
  ∑ u ∈ strip n, ∑ t ∈ medium n, ∑ q ∈ small n, tag n p u t q
def fullCost (n : ℕ) :=
  ∑ p ∈ samples (n/2) (5*n/8), charge n p

lemma tag_nn (n p u t q : ℕ) : 0 ≤ tag n p u t q := by
  unfold tag
  split
  · exact mul_nonneg (sq_nonneg _) (penalty_nn _ _)
  exact le_rfl
lemma charge_nn (n p : ℕ) : 0 ≤ charge n p :=
  sum_nonneg fun u _ => sum_nonneg fun t _ => sum_nonneg fun q _ => tag_nn n p u t q

lemma charge_at (hu : u ∈ strip n) (ht : t ∈ medium n) (hq : q ∈ small n)
    (hp : p ∈ paired n (u*q*t)) :
    log n ^ 2 * penalty n q ≤ charge n p := by
  have h1 : tag n p u t q ≤ ∑ q ∈ small n, tag n p u t q :=
    single_le_sum (fun j _ => tag_nn n p u t j) hq
  rw [tag,ite_eq_left hp] at h1
  exact (h1.trans (single_le_sum
    (fun j _ => sum_nonneg (fun i _ => tag_nn n p u j i)) ht)).trans
    (single_le_sum (fun a _ => sum_nonneg (fun j _ => sum_nonneg
      (fun i _ => tag_nn n p a j i))) hu)

lemma tag_sum (n u t q : ℕ) :
    ∑ p ∈ samples (n/2) (5*n/8), tag n p u t q =
    ((paired n (u*q*t)).card:ℝ)*log n^2 * penalty n q := by
  have hs : (samples (n/2) (5*n/8)).filter (fun p => p ∈ paired n (u*q*t)) =
      paired n (u*q*t) := by
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun hp => ⟨(mem_filter.mp hp).1,hp⟩⟩
  simp only [tag,← sum_filter,hs,sum_const,nsmul_eq_mul]
  rw [mul_assoc _ (log n^2) (penalty n q)]

lemma full_eq (n : ℕ) :
    fullCost n = ∑ u ∈ strip n, ∑ t ∈ medium n, ∑ q ∈ small n,
      ((paired n (u*q*t)).card:ℝ)*log n^2 * penalty n q := by
  rw [fullCost]
  unfold charge
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => tag_sum n u t q

#print axioms charge_at
#print axioms tag_sum
#print axioms full_eq

end ZwsAudit.Shell
end
