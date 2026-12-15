import ZwsCheckWaves

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The actual divisor coefficient of the prime cross moment. -/

open SpectralChen.Wave.Cut

def weight (N d : ℕ) := pA.coeff pB N d

theorem expansion (N : ℕ) (hm : m ≠ 0) :
    (reflectedWaves N).F m = ∑ d ∈ m.divisors, weight N d := by
  change A (lengths N m) * B (lengths N m) = _
  rw [←readA N hm,←readB N hm, read_mul]
  rfl

theorem one_coeff (N : ℕ) : weight N 1 = b := by
  have z := expansion N (show (1:ℕ) ≠ 0 by decide)
  have j : Hidden N 1 := fun _ h k => (h.ne_one (Nat.eq_one_of_dvd_one k)).elim
  simpa only [flat_F j,Nat.divisors_one,Finset.sum_singleton] using z.symm

theorem X_prime {x : ℝ} (h : a ≤ x) (u : x ≤ b) :
    A [x] * B [x] = x := by
  have z : ∀ v ∈ ([]:List ℝ), 0 ≤ v := by simp
  rw [AB,X_inert z h]
  simp only [X,diff,ramp_pos a_pos.le,ramp_pos b_pos.le,ramp_pos (sub_nonneg.mpr u)]
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ a_pos.ne']

theorem coeff_prime (hp : p.Prime) (h : a ≤ len N p) (u : len N p ≤ b) :
    weight N p = len N p - b := by
  have f : (reflectedWaves N).F p = len N p := by
    change A (lengths N p) * B (lengths N p) = _
    rw [lengths_prime hp,X_prime h u]
  have z := expansion N hp.ne_zero
  rw [f,Nat.Prime.divisors hp,sum_pair (Ne.symm hp.ne_one),one_coeff] at z
  linarith

#print axioms expansion
#print axioms coeff_prime

end ZwsAudit
end
