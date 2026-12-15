import ZwsCheckCoefficient

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The triple convolution clause of the accepted moving-residue estimate.
The fixed-residue variant writes q / r / s, equal to q / (r*s). -/

def Triple (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∀ R S T : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ T → R*S*T = Q →
    ∃ α β γ : ℕ → ℝ,
      (∀ n : ℕ, |α n| ≤ 1 ∧ ((n=0 ∨ R < (n:ℝ)) → α n = 0)) ∧
      (∀ n : ℕ, |β n| ≤ 1 ∧ ((n=0 ∨ S < (n:ℝ)) → β n = 0)) ∧
      (∀ n : ℕ, |γ n| ≤ 1 ∧ ((n=0 ∨ T < (n:ℝ)) → γ n = 0)) ∧
      (∀ q : ℕ, 1 ≤ q →
        lam q = ∑ r ∈ q.divisors, ∑ s ∈ (q / r).divisors, α r * β s * γ (q/(r*s)))

variable {lam : ℕ → ℝ}

theorem large_prime_vanish (h : Triple Q lam) (one : 1 ≤ Q)
    (hpr : p.Prime) (bound : Q^(1/3:ℝ) < (p:ℝ)) : lam p = 0 := by
  have h₁ : 1 ≤ Q^(1/3:ℝ) := Real.one_le_rpow one (by norm_num)
  have h₂ : Q^(1/3:ℝ)*Q^(1/3:ℝ)*Q^(1/3:ℝ) = Q := by
    rw [←Real.rpow_add (by linarith : 0 < Q),←Real.rpow_add (by linarith : 0 < Q)]
    norm_num
  obtain ⟨α,β,γ,ha,hb,hc,hq⟩ := h _ _ _ h₁ h₁ h₁ h₂
  have x₁ := (ha p).2 (.inr bound)
  have x₂ := (hb p).2 (.inr bound)
  have x₃ := (hc p).2 (.inr bound)
  rw [hq p hpr.pos,hpr.divisors,sum_pair (Ne.symm hpr.ne_one),Nat.div_one,hpr.divisors,
    sum_pair (Ne.symm hpr.ne_one)]
  simp [x₁,x₂,x₃]

def leftEnd : ℝ := 21/100
def rightEnd : ℝ := 29/100

def Gap (N : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (N:ℝ)^leftEnd < p → w p = 0

theorem vanish (hn : 1 < N) (h : Triple Q lam) (one : 1 ≤ Q)
    (lim : Q ≤ (N:ℝ)^(5/8:ℝ)) : Gap N lam := by
  intro p hp z
  have n : 1 < (N:ℝ) := by exact_mod_cast hn
  refine large_prime_vanish h one hp (lt_of_le_of_lt ?_ z)
  calc
    _ ≤ ((N:ℝ)^(5/8:ℝ))^(1/3:ℝ) :=
      Real.rpow_le_rpow (by linarith) lim (by norm_num)
    _ ≤ _ := by
      rw [←Real.rpow_mul (by positivity : 0 ≤ (N:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le n.le
      norm_num [leftEnd]

theorem linear_gap {ι : Type} (f : ι → ℕ → ℝ) (d : ι → ℝ) (s : Finset ι)
    (l : ∀ i∈s, Gap N (f i)) : Gap N (fun p => ∑ i ∈ s, d i * f i p) := by
  intro p hp z
  exact sum_eq_zero (fun i h => by rw [l i h p hp z,mul_zero])

#print axioms large_prime_vanish
#print axioms vanish
#print axioms linear_gap

end ZwsAudit
end
