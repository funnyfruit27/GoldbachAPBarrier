import ZwsCheckPositiveEncoding

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def survivesAt (P : Finset ℕ) (r : ℕ) := Sieve.density (flag r) P
def major (J : Finset (Finset ℕ)) (r : ℕ) := alt J (flag r)
def stable (u : ℕ) (f : ℕ → ℝ) := ∀ r s : ℕ, u < s → s.Prime → f (r*s) = f r

def realSum (n a b u : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ Icc 1 (n/u), f r * link n a b u r

def expSum (n a b u : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ Icc 1 (n/u), f r * ideal n a b u r

def largeLog (u m : ℕ) : ℝ := ∑ s ∈ m.divisors.filter (u < ·), theta s

theorem theta_nn (s : ℕ) : 0 ≤ theta s := by
  unfold theta
  split
  · exact Real.log_natCast_nonneg s
  exact le_rfl

theorem largeLog_le (u : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    largeLog u m ≤ Real.log n := by
  refine le_trans ?_ (Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.mpr hn))
  rw [largeLog,← ArithmeticFunction.vonMangoldt_sum,sum_filter]
  refine sum_le_sum fun s _ => ?_
  split
  · exact sub_nonneg.mp (excess_pos s)
  exact ArithmeticFunction.vonMangoldt_nonneg

variable {P : Finset ℕ} {J : Finset (Finset ℕ)}

theorem flag_same (hp : p ≤ u) (hp' : p.Prime) (hs : u < s) (hs' : s.Prime) (r : ℕ) :
    flag (r*s) p = flag r p := by
  have h : ¬p ∣ s := by
    rw [Nat.dvd_prime hs']
    exact fun ht => ht.elim hp'.ne_one (fun he => (hp.trans_lt hs).ne he)
  simp [flag,hp'.dvd_mul,h]

theorem stable_survives (hp : ∀ q ∈ P, q ≤ u ∧ Nat.Prime q) :
    stable u (survivesAt P) := by
  intro r s hs hs'
  unfold survivesAt Sieve.density
  exact prod_congr rfl fun p ht =>
    congrArg (fun x : ℝ => 1 - x) (flag_same (hp p ht).1 (hp p ht).2 hs hs' r)

theorem stable_major (hp : ∀ q ∈ P, q ≤ u ∧ Nat.Prime q)
    (hj : ∀ S ∈ J, S ⊆ P) : stable u (major J) := by
  intro r s hs hs'
  unfold major alt
  refine sum_congr rfl fun S hS => congrArg (fun x : ℝ => (-1:ℝ)^S.card * x) ?_
  refine prod_congr rfl fun p ht => ?_
  exact flag_same (hp p (hj S hS ht)).1 (hp p (hj S hS ht)).2 hs hs' r

theorem exchange_stable (hw : Window n a b) (hu : 1 ≤ u) (ht : stable u F) :
    realSum n a b u F = ∑ p ∈ samples a b, logWeight p * (F (n-p) * largeLog u (n-p)) := by
  let f := fun p s : ℕ => theta p * (F (n-p) * theta s)
  have he : Balance.response n a b (fun m => F m * largeLog u m) =
      ∑ p ∈ Ioc a b, ∑ s ∈ (n-p).divisors.filter (u < ·), f p s := by
    rw [← observed_theta,observed]
    exact sum_congr rfl fun p _ => by rw [largeLog,mul_sum,mul_sum]
  rw [swap_pair hw hu] at he
  change realSum n a b u F = Balance.response n a b (fun m => F m * largeLog u m)
  rw [he,realSum]
  refine sum_congr rfl fun r hr => ?_
  rw [link,Zero.row,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  unfold f
  by_cases h : s.Prime
  · obtain ⟨h1,h2,-⟩ := (in_zone hw (mem_Icc.mp hr).1).mp hs
    rw [Nat.sub_sub_self h2,ht r s h1 h]
    ring
  simp [theta,h]

#print axioms largeLog_le
#print axioms stable_major
#print axioms stable_survives
#print axioms exchange_stable

end ZwsAudit.Positive
end
