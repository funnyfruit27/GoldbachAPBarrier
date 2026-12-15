import ZwsCheckMass

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
variable {X i s : ℕ}
/-! A finite first moment of the same singular series, with its Euler factors kept. -/
def localTerm (p n : ℕ) : ℝ :=
  if p∣n then ((p:ℝ)-1)/((p:ℝ)-2) else 1

def rawTerm (p : ℕ) : ℝ := 1 - 1/((p:ℝ)-1)^2

def adjusted (s : Finset ℕ) (n : ℕ) :=
  ∏ p∈s, rawTerm p * localTerm p n

def good (s : Finset ℕ) := ∀ p∈s, p.Prime ∧ 2 < p

variable {S : Finset ℕ}

theorem local_pos (u : 2 < p) (n : ℕ) : 0 < localTerm p n := by
  have h : 2 < (p:ℝ) := by exact_mod_cast u
  unfold localTerm
  split
  · exact div_pos (by linarith) (by linarith)
  · exact one_pos

theorem raw_pos (u : 2 < p) : 0 < rawTerm p := by
  have h : 2 < (p:ℝ) := by exact_mod_cast u
  have l : (1:ℝ) < ((p:ℝ)-1)^2 := one_lt_pow₀ (by linarith) (by decide)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < ((p:ℝ)-1)^2)).mpr (by linarith))

theorem raw_fix (u : 2 < p) :
    rawTerm p * (1 + 1/((p:ℝ)-2)*(1/p)) = 1 := by
  have h : 2 < (p:ℝ) := by exact_mod_cast u
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  have h₃ : (p:ℝ) ≠ 0 := by linarith
  unfold rawTerm
  field_simp
  ring

theorem prime_cancel (u : good S) (hp : p.Prime) (o : p∉S) (n : ℕ) :
    adjusted S (p*n) = adjusted S n := by
  refine prod_congr rfl fun i hi => ?_
  have z : ¬i∣p := fun g => o ((((Nat.dvd_prime hp).mp g).resolve_left (u i hi).1.ne_one) ▸ hi)
  simp [localTerm,(u i hi).1.dvd_mul,z]

theorem multiples (u : good S) (hp : p.Prime) (o : p∉S) (X : ℕ) :
    ∑ n ∈ (Icc 1 X).filter (fun i => p∣i), adjusted S n =
      ∑ n ∈ Icc 1 (X/p), adjusted S n := by
  symm
  apply sum_bij' (fun n _ => p*n) (fun n _ => n/p)
  · intro i hi
    obtain ⟨v,w⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos v,?_⟩,dvd_mul_right ..⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp.pos).mp w
  · intro i hi
    obtain ⟨v,d⟩ := mem_filter.mp hi
    obtain ⟨v,w⟩ := mem_Icc.mp v
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd v d) hp.pos,Nat.div_le_div_right w⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp.pos
  · exact fun _ hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
  · exact fun i _ => (prime_cancel u hp o i).symm

theorem next_sum (u : good S) (hp : p.Prime) (t : 2<p) (o : p∉S) (X : ℕ) :
    ∑ n ∈ Icc 1 X, adjusted (insert p S) n = rawTerm p *
       ((∑ n ∈ Icc 1 X, adjusted S n) + 1/((p:ℝ)-2) * ∑ n ∈ Icc 1 (X/p), adjusted S n) := by
  rw [←multiples u hp o X,sum_filter, mul_sum, ←sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [adjusted,prod_insert o]
  change rawTerm p * localTerm p n * adjusted S n = _
  have v : (p:ℝ)-2 ≠ 0 := by
    have : (2:ℝ) < p := by exact_mod_cast t
    linarith
  unfold localTerm
  split
  · field_simp
    ring
  · ring

#print axioms next_sum

end ZwsAudit
end
