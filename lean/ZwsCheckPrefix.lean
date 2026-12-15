import ZwsCheckSecond
import ZwsCheckRegion

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Keep a finite initial Euler product to control the left end of a window. -/
variable {s : Finset ℕ} {X i : ℕ}

theorem prefix_block (u : good s) : ∃ C : ℝ, ∀ X : ℕ,
    (X:ℝ)-C ≤ ∑ n ∈ Icc 1 X, adjusted s n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun X => by simp [adjusted,Nat.card_Icc]⟩
  | @insert p s o ih =>
    have v := u p (mem_insert_self _ _)
    have e₁ : good s := fun i hi => u i (mem_insert_of_mem hi)
    obtain ⟨C,hC⟩ := ih e₁
    have hp : 2 < (p:ℝ) := by exact_mod_cast v.2
    have z : 0 < (p:ℝ)-2 := by linarith
    refine ⟨rawTerm p * (C + 1/((p:ℝ)-2)*(1+C)),fun X => ?_⟩
    have x₁ : (X:ℝ)/p - 1 ≤ ((X/p:ℕ):ℝ) := by
      have r₀ : (X:ℝ) < (((X/p:ℕ):ℝ)+1)*p := by
        have v₀ := Nat.mod_lt X v.1.pos
        have t₁ := Nat.mod_add_div X p
        have b₁ : X < (X/p+1)*p := by
          rw [Nat.add_mul,Nat.mul_comm (X/p)]
          omega
        exact_mod_cast b₁
      linarith only [(div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr r₀]
    rw [next_sum e₁ v.1 v.2 o X]
    have f : (X:ℝ)/p-1-C ≤ ∑ n ∈ Icc 1 (X/p), adjusted s n :=
      (sub_le_sub x₁ le_rfl).trans (hC _)
    have y := mul_le_mul_of_nonneg_left
      (add_le_add (hC X) (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1/((p:ℝ)-2))))
      (raw_pos v.2).le
    refine le_trans ?_ y
    have w := congrArg (fun z : ℝ => z*X) (raw_fix v.2)
    simp only [div_eq_mul_inv] at w ⊢
    linarith only [w]

theorem enough_factors : ∃ s : Finset ℕ, good s ∧
    ∏ p ∈ s, rawTerm p < (201/200)*primeProduct := by
  have h : primeProduct < 201/200*primeProduct := by linarith only [primeProduct_lower]
  rw [←product_eq] at h
  obtain ⟨s,v⟩ := (twin_converges.hasProd.eventually (eventually_lt_nhds h)).exists
  refine ⟨s.filter (fun p => p.Prime ∧ 2<p),fun _ hp => (mem_filter.mp hp).2,?_⟩
  rw [prod_filter,←product_eq]
  exact v

theorem from_partial (u : good s)
    (v : ∏ p ∈ s, rawTerm p < (201/200)*primeProduct)
    (hi : i ∈ Icc 1 X) : (199/100)*adjusted s i ≤ singularSeries (2*i) := by
  let Y := max X (s.sup id)
  have p₁ : s ⊆ smallOdd Y := by
    intro l hl
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨le_trans (show l ≤ s.sup id from le_sup (f:=id) hl) (le_max_right _ _),(u _ hl).1⟩,(u _ hl).2⟩
  have t₁ : i ∈ Icc 1 Y := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
    (mem_Icc.mp hi).2.trans (le_max_left _ _)⟩
  have b₀ : ∏ p ∈ s, localTerm p i ≤ localCorrection (2*i) := by
    rw [odd_correction t₁]
    apply Finset.prod_le_prod_of_subset_of_one_le₀ p₁
      (fun p hp => (local_pos (u p hp).2 _).le)
    intro p hp _
    have j : 2 < (p:ℝ) := by exact_mod_cast (odd_good Y p hp).2
    unfold localTerm
    split
    · exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
    · exact le_rfl
  have b₁ : 0 ≤ ∏ p ∈ s, localTerm p i := prod_nonneg (fun p hp => (local_pos (u p hp).2 _).le)
  rw [adjusted,prod_mul_distrib,singularSeries,←mul_assoc]
  exact mul_le_mul (by linarith only [v,primeProduct_lower]) b₀ b₁
    (mul_nonneg (by norm_num) (by linarith only [primeProduct_lower]))

theorem mean_interval :
    ∀ᶠ X : ℕ in atTop,
    ∑ i ∈ Ioc (3*X) (5*X), singularSeries (2*i) ≤ 41/10 * (X:ℝ) := by
  obtain ⟨s,u,v⟩ := enough_factors
  obtain ⟨C,h⟩ := prefix_block u
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (100*C))] with X x₀
  have a₁ := sum_le_sum (s:=Icc 1 (3*X)) (fun _ hi => from_partial u v hi)
  rw [←mul_sum] at a₁
  have v₁ := h (3*X)
  have v₂ := mean_two (5*X)
  have e₁ : Icc 1 (3*X) ⊆ Icc 1 (5*X) := by
    intro i hi
    have z := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨z.1,by omega⟩
  have e₂ : Icc 1 (5*X) \ Icc 1 (3*X) = Ioc (3*X) (5*X) := by
    ext i
    rw [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have w := sum_sdiff e₁ (f:=fun i => singularSeries (2*i))
  rw [e₂] at w
  push_cast at v₁ v₂
  linarith only [a₁,v₁,v₂,w,x₀,Nat.cast_nonneg (α:=ℝ) X]

#print axioms mean_interval

end ZwsAudit.Nine
end
