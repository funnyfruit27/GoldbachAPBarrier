import ZwsCheckDickman

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The Liouville sign distinguishes singletons from two factors on the
actual positive support. On the uncut signed weights we only need an
inequality, which gets rid of the positive part operation altogether. -/

def liouvilleSign (m : ℕ) : ℝ := (-1 : ℝ) ^ ArithmeticFunction.cardFactors m
def flipSign (N m : ℕ) := if m ∈ middle N then liouvilleSign m else 1
def rawReflectedTerm (N m : ℕ) := score (reflectedWaves N) m (N-m)
def rawNet (N : ℕ) := ∑ m ∈ center N, rawReflectedTerm N m
def switched (N : ℕ) := ∑ m ∈ center N, flipSign N m * rawReflectedTerm N m
def middleNet (N : ℕ) := ∑ m ∈ middle N, gain N m
def middleParity (N : ℕ) := ∑ m ∈ middle N, liouvilleSign m * gain N m

theorem sign_le (m : ℕ) : liouvilleSign m ≤ 1 := by
  have h : |liouvilleSign m| = 1 := by simp [liouvilleSign,abs_pow]
  exact (le_abs_self _).trans h.le

theorem parity_single (n : 1024 ≤ N) (h : m ∈ center N) :
    (1-liouvilleSign m) * gain N m = 2 * mirror N m := by
  rw [←single_gain n h]
  by_cases u : Partner m ∧ (N-m).Prime
  · by_cases t₁ : m.Prime
    · rw [weight_prime t₁,liouvilleSign,ArithmeticFunction.cardFactors_apply_prime t₁]
      ring
    · rw [weight_double u.1 t₁,liouvilleSign,ArithmeticFunction.cardFactors_apply,
          semiprime_iff_length.mp (u.1.resolve_left t₁)]
      ring
  · rw [gain_zero n h u]
    ring

theorem exact_parity (n : 1024 ≤ N) :
    middleNet N - middleParity N = 2 * both N := by
  unfold middleNet middleParity both
  rw [←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  simpa only [sub_mul,one_mul] using parity_single n (mem_filter.mp hm).1

theorem parity_raw (n : 1024 ≤ N) :
    rawNet N - switched N ≤ 2 * both N := by
  unfold rawNet switched both
  rw [←sum_sub_distrib,mul_sum,middle,sum_filter]
  refine sum_le_sum fun i hi => ?_
  by_cases h : 3*N ≤ 8*i ∧ 8*i ≤ 5*N
  · rw [ite_eq_left h,flipSign,ite_eq_left (show i ∈ middle N from mem_filter.mpr ⟨hi,h⟩),
        ←parity_single n hi,sub_mul,one_mul]
    have u : rawReflectedTerm N i ≤ gain N i := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (sign_le i))]
  · have a : i ∉ middle N := fun j => h (mem_filter.mp j).2
    rw [ite_eq_right h,flipSign,ite_eq_right a,one_mul,sub_self]

#print axioms sign_le
#print axioms parity_single
#print axioms exact_parity
#print axioms parity_raw

end ZwsAudit
end
