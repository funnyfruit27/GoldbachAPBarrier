import ZwsCheckAverage

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Uniform second moment for the precise singular series of the theorem.
A third copy of the local twin factor pays for the variance. -/
variable {s : Finset ℕ} {X i : ℕ}

def twinBlock (s : Finset ℕ) (i : ℕ) :=
  adjusted s i ^ 2 * ∏ p ∈ s, rawTerm p

def extra (p : ℕ) := (((p:ℝ)-1)/((p:ℝ)-2))^2 - 1

theorem extra_nonneg (u : 2 < p) : 0 ≤ extra p := by
  have t₀ : 2 < (p:ℝ) := by exact_mod_cast u
  exact sub_nonneg.mpr (one_le_pow₀ ((le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr
    (by linarith)))

theorem local_square (u : 2 < p) : rawTerm p ^ 3 * (1 + extra p / p) ≤ 1 := by
  have t₀ : 2 < (p:ℝ) := by exact_mod_cast u
  have s₀ : 0 < (p:ℝ)-2 := by linarith
  have s₁ : 0 < (p:ℝ)-1 := by linarith
  have s₂ : 0 < (p:ℝ) := by linarith
  calc
    _ = 1 - (((p:ℝ)-2)*(p-1:ℝ)^2+1)/(p-1:ℝ)^5 := by
      unfold rawTerm extra
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem double_multiples (u : good s) (hp : p.Prime) (o : p∉s) (X : ℕ) :
    ∑ i ∈ (Icc 1 X).filter (fun i => p∣i), twinBlock s i =
      ∑ i ∈ Icc 1 (X/p), twinBlock s i := by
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
  · intro n _
    simp only [twinBlock,prime_cancel u hp o]

theorem double_step (u : good s) (hp : p.Prime) (o : p∉s) (X : ℕ) :
    ∑ i ∈ Icc 1 X, twinBlock (insert p s) i = rawTerm p ^ 3 *
      ((∑ i ∈ Icc 1 X, twinBlock s i) + extra p * ∑ i ∈ Icc 1 (X/p), twinBlock s i) := by
  rw [←double_multiples u hp o X,sum_filter,mul_sum,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold twinBlock adjusted
  rw [prod_insert o,prod_insert o]
  by_cases v : p∣i
  · rw [ite_eq_left v,localTerm,ite_eq_left v,extra]
    ring
  · rw [ite_eq_right v,localTerm,ite_eq_right v]
    ring

theorem double_volume (u : good s) (X : ℕ) :
    ∑ i ∈ Icc 1 X, twinBlock s i ≤ (X:ℝ) := by
  induction s using Finset.induction_on generalizing X with
  | empty => simp [twinBlock,adjusted,Nat.card_Icc]
  | @insert p s o ih =>
    have v := u p (mem_insert_self _ _)
    have e₁ : good s := fun i hi => u i (mem_insert_of_mem hi)
    have h : 2 < (p:ℝ) := by exact_mod_cast v.2
    have hp : 0 < (p:ℝ) := by linarith
    have x₁ : ((X/p:ℕ):ℝ) ≤ (X:ℝ)/p := by
      apply (le_div_iff₀ hp).mpr
      exact_mod_cast Nat.div_mul_le_self X p
    rw [double_step e₁ v.1 o X]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (ih e₁ X) (mul_le_mul_of_nonneg_left ((ih e₁ (X/p)).trans x₁)
        (extra_nonneg v.2))) (pow_nonneg (raw_pos v.2).le 3)).trans ?_
    convert mul_le_mul_of_nonneg_right (local_square v.2) (Nat.cast_nonneg (α:=ℝ) X)
      using 1 <;> ring

theorem singular_second (X : ℕ) :
    ∑ i ∈ Icc 1 X, singularSeries (2*i)^2 ≤ 8*(X:ℝ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (double_volume (odd_good X) X)
    (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold singularSeries twinBlock adjusted
  rw [prod_mul_distrib,←odd_correction hi]
  let u := ∏ p ∈ smallOdd X, rawTerm p
  have v : primeProduct ≤ u := odd_prime_product X
  have h := primeProduct_lower
  have t₀ : 0 ≤ primeProduct := by linarith
  have f : primeProduct^2 ≤ 2 * u^2 * u := by
    have a₀ := pow_le_pow_left₀ t₀ v 2
    have a₁ := mul_le_mul_of_nonneg_left (h.trans v) (sq_nonneg u)
    linarith only [a₀,a₁]
  have w := mul_le_mul_of_nonneg_right f (sq_nonneg (localCorrection (2*i)))
  dsimp [u] at w
  linarith only [w]

#print axioms local_square
#print axioms singular_second

end ZwsAudit.Nine
end
