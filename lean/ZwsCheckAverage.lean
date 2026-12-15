import ZwsCheckMean

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

variable {S : Finset ℕ} {X n i : ℕ}

theorem mean_one (u : good S) (X : ℕ) :
    ∑ n ∈ Icc 1 X, adjusted S n ≤ (X:ℝ) := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    simp [adjusted,Nat.card_Icc]
  | @insert p s o ih =>
    have v := u p (mem_insert_self _ _)
    have e₁ : good s := fun i hi => u i (mem_insert_of_mem hi)
    have h : 2 < (p:ℝ) := by exact_mod_cast v.2
    have lo : 0 < (p:ℝ)-2 := by linarith
    have x₁ : ((X/p:ℕ):ℝ) ≤ (X:ℝ)/p := by
      apply (le_div_iff₀ (by linarith : 0 < (p:ℝ))).mpr
      exact_mod_cast Nat.div_mul_le_self X p
    rw [next_sum e₁ v.1 v.2 o X]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (ih e₁ X) (mul_le_mul_of_nonneg_left ((ih e₁ (X/p)).trans x₁)
        (by positivity : 0 ≤ 1/((p:ℝ)-2)))) (raw_pos v.2).le).trans ?_
    refine le_of_eq ?_
    calc
      _ = (rawTerm p * (1+1/((p:ℝ)-2)*(1/p))) * X := by ring
      _ = _ := by rw [raw_fix v.2,one_mul]

def smallOdd (X : ℕ) := (Nat.primesLE X).filter (fun i => 2 < i)

theorem odd_good (X : ℕ) : good (smallOdd X) :=
  fun _ h => ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem odd_prime_product (X : ℕ) :
    primeProduct ≤ ∏ p ∈ smallOdd X, rawTerm p := by
  rw [←product_eq]
  have h : (∏' p, twin p) ≤ ∏ p ∈ smallOdd X, twin p := by
    refine le_of_tendsto twin_converges.hasProd ?_
    filter_upwards [eventually_ge_atTop (smallOdd X)] with s hs
    exact prod_le_prod_of_subset_of_le_one₀ hs (fun i _ => (twin_bounds i).1)
      (fun i _ _ => (twin_bounds i).2)
  refine h.trans_eq (prod_congr rfl fun i hi => ?_)
  exact ite_eq_left (odd_good _ i hi)

theorem odd_correction (hn : n ∈ Icc 1 X) :
    localCorrection (2*n) = ∏ p ∈ smallOdd X, localTerm p n := by
  have h := mem_Icc.mp hn
  have y : 0 < n := h.1
  have w : 0 < 2*n := by omega
  have q : (2*n).primeFactors.filter (2 < ·) =
      (smallOdd X).filter (fun p => p∣n) := by
    ext p
    constructor
    · intro z
      obtain ⟨v,g⟩ := mem_filter.mp z
      obtain ⟨a₁,b₁⟩ := (Nat.mem_primeFactors_of_ne_zero w.ne').mp v
      have l := (a₁.dvd_mul.mp b₁).resolve_left (fun j => (not_le_of_gt g) (Nat.le_of_dvd (by decide) j))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd y l).trans h.2,a₁⟩,g⟩,l⟩
    · intro z
      obtain ⟨v,g⟩ := mem_filter.mp z
      have k₁ := odd_good X p v
      exact mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero w.ne').mpr
        ⟨k₁.1,dvd_mul_of_dvd_right g 2⟩,k₁.2⟩
  unfold localCorrection
  rw [q,prod_filter]
  rfl

theorem mean_two (X : ℕ) :
    ∑ n ∈ Icc 1 X, singularSeries (2*n) ≤ 2*(X:ℝ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mean_one (odd_good X) X) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [singularSeries,adjusted,prod_mul_distrib,←odd_correction hi,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (odd_prime_product X) (zero_le_one.trans (localCorrection_lower _)))
    (by norm_num)

#print axioms mean_two

end ZwsAudit
end
