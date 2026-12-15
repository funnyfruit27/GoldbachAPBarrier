import ZwsCheckScreenedBend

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

lemma log_prod (n : ℕ) (hu : ∀ p ∈ U, Nat.Prime p) :
    coordinate n (modulus U) = ∑ p ∈ U, coordinate n p := by
  rw [coordinate,modulus,Nat.cast_prod,Real.log_prod]
  · simp only [coordinate,sum_div]
  exact fun p hp => Nat.cast_ne_zero.mpr (hu p hp).ne_zero

lemma size_left (hl : 0 < log n) (hm : 0 < m) (hm' : m ≤ n) (hr : r ∈ largePrimes n m) :
    coordinate n r + coordinate n (root n m) +
      (∑ q ∈ (largePrimes n m).erase r, coordinate n q) ≤ 1 := by
  have h1 := coord_mono hl (mod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1))
    (show modulus m.primeFactors ≤ n from (Nat.le_of_dvd hm m.prod_primeFactors_dvd).trans hm')
  rw [log_prod n (fun p hp => (Nat.mem_primeFactors.mp hp).1),
    show coordinate n n = 1 by rw [coordinate,div_self hl.ne']] at h1
  have h2 : (∑ q ∈ smalls n m, coordinate n q) +
      (∑ q ∈ largePrimes n m, coordinate n q) = ∑ q ∈ m.primeFactors, coordinate n q := by
    simpa only [smalls,largePrimes,not_le] using sum_filter_add_sum_filter_not
      m.primeFactors (fun q => coordinate n q ≤ 17/100) (coordinate n)
  rw [← h2,← add_sum_erase _ (coordinate n) hr] at h1
  rw [root,log_prod n (small_prime n m)]
  linarith

lemma short_others (hl : 0 < log n) (hm : 0 < m) (hm' : m ≤ n) (hr : r ∈ largePrimes n m)
    (hc : left < coordinate n r + coordinate n (root n m)) :
    (largePrimes n m).card ≤ 3 ∧
    (∑ q ∈ (largePrimes n m).erase r, coordinate n q) < 1-left := by
  have h1 := size_left hl hm hm' hr
  have h2 : (∑ q ∈ (largePrimes n m).erase r, coordinate n q) < 1-left :=
    by linarith only [h1,hc]
  refine ⟨?_,h2⟩
  by_contra! h3
  have h4 : (3:ℝ) ≤ ((largePrimes n m).erase r).card := by
    exact_mod_cast (show 3 ≤ ((largePrimes n m).erase r).card by
      rw [card_erase_of_mem hr];omega)
  have h5 := sum_le_sum (s := (largePrimes n m).erase r) (fun q hq =>
    (large_spec.mp (mem_of_mem_erase hq)).2.2.2.le)
  rw [sum_const,nsmul_eq_mul] at h5
  unfold left at h2
  linarith only [h2,h4,h5]

lemma zero_at_root (hl : 0 < log n) (h0 : 1 < root n m)
    (hc : coordinate n r + coordinate n (root n m) ≤ left) : weight n r m = 0 := by
  rw [weight,← mobius_zero h0]
  refine sum_congr rfl fun d hd => ?_
  have h := coord_mono hl (Nat.pos_of_mem_divisors hd)
    (Nat.le_of_dvd (root_pos n m) (Nat.mem_divisors.mp hd).1)
  rw [early (show coordinate n r + coordinate n d ≤ left by linarith only [h,hc]),mul_one]

theorem four (hl : 0 < log n) (hm : 0 < m) (hm' : m ≤ n)
    (hr : r ∈ largePrimes n m) (h0 : 1 < root n m) (hx : 4 ≤ (largePrimes n m).card) :
    weight n r m = 0 := by
  apply zero_at_root hl h0
  by_contra! h
  have hh := (short_others hl hm hm' hr h).1
  omega

#print axioms size_left
#print axioms short_others
#print axioms zero_at_root
#print axioms four

end ZwsAudit.Screened
end
