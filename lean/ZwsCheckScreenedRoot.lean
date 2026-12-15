import ZwsCheckScreenedSmooth
import ZwsCheckHingeLinear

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

def smalls (n m : ℕ) := m.primeFactors.filter (fun p => coordinate n p ≤ 17/100)
def largePrimes (n m : ℕ) := m.primeFactors.filter (fun p => 17/100 < coordinate n p)
def root (n m : ℕ) := modulus (smalls n m)

lemma small_spec : p ∈ smalls n m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ coordinate n p ≤ 17/100 := by
  simp only [smalls,mem_filter,Nat.mem_primeFactors,and_assoc]

lemma large_spec : p ∈ largePrimes n m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ 17/100 < coordinate n p := by
  simp only [largePrimes,mem_filter,Nat.mem_primeFactors,and_assoc]

lemma small_prime (n m : ℕ) : ∀ p ∈ smalls n m, Nat.Prime p :=
  fun _ hp => (small_spec.mp hp).1

lemma root_pos (n m : ℕ) : 0 < root n m := mod_pos (small_prime n m)
lemma root_dvd (n m : ℕ) : root n m ∣ m :=
  (mod_dvd (small_prime n m)).mpr (fun _ hp => (small_spec.mp hp).2.1)

lemma root_primes (n m : ℕ) : (root n m).primeFactors = smalls n m :=
  Nat.primeFactors_prod (small_prime n m)

lemma root_smooth (n m : ℕ) : Smooth n (root n m) := by
  intro q hq hd
  have h := Nat.mem_primeFactors.mpr ⟨hq,hd,(root_pos n m).ne'⟩
  rw [root_primes] at h
  exact (small_spec.mp h).2.2.2

lemma root_complete (hm : 0 < m) (hd : Smooth n d) (hs : Squarefree d) (he : d ∣ m) :
    d ∣ root n m := by
  have hh : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hs
  rw [← hh]
  refine (mod_dvd (fun p hp => (Nat.mem_primeFactors.mp hp).1)).mpr ?_
  intro p hp
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have h : p ∈ smalls n m := small_spec.mpr ⟨hp,hpd.trans he,hm.ne',hd p hp hpd⟩
  rw [← root_primes] at h
  exact (Nat.mem_primeFactors.mp h).2.1

theorem root_sum (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (Smooth n), mob d * f d) =
      ∑ d ∈ (root n m).divisors, mob d * f d := by
  symm
  refine sum_subset (fun d hd => ?_) ?_
  · obtain ⟨he,_⟩ := Nat.mem_divisors.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he.trans (root_dvd n m),hm.ne'⟩,
      smooth_of_dvd (root_smooth n m) he⟩
  intro d hd hx
  obtain ⟨hd,hs⟩ := mem_filter.mp hd
  have he : ¬Squarefree d := fun hf =>
    hx (Nat.mem_divisors.mpr ⟨root_complete hm hs hf (Nat.mem_divisors.mp hd).1,(root_pos n m).ne'⟩)
  simp only [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree he,Int.cast_zero,zero_mul]

#print axioms root_dvd
#print axioms root_smooth
#print axioms root_complete
#print axioms root_sum

end ZwsAudit.Screened
end
