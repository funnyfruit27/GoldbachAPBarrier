import ZwsCheckMove

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- One exceptional set suffices for the entire family of cutoffs. -/
def block (X : ℕ) := (Icc X (2*X)).filter Even
def column (m : ℕ) := ∑ n ∈ (Ioc 0 (2*m)).filter Even, discrepancy n m
def Columns : Prop :=
  ∀ a : ℕ, ∀ᶠ m : ℕ in atTop, column m * Real.log m ^ a ≤ (m:ℝ)^2

theorem mem_block : n ∈ block X ↔ X ≤ n ∧ n ≤ 2*X ∧ Even n := by
  simp only [block,mem_filter,mem_Icc,and_assoc]

theorem row_to_col (x₀ : 1 ≤ X) (m : ℕ) :
    ∑ n ∈ block X, discrepancy n m ≤ column m := by
  let s := (block X).filter (fun n => n ≤ 2*m)
  have e : s ⊆ (Ioc 0 (2*m)).filter Even := by
    intro n h
    obtain ⟨v,u⟩ := mem_filter.mp h
    have a := mem_block.mp v
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u⟩,a.2.2⟩
  have w : ∑ n ∈ s, discrepancy n m = ∑ n ∈ block X, discrepancy n m := by
    refine sum_subset (filter_subset _ _) fun n hn h => ?_
    have : 2*m<n := lt_of_not_ge fun v => h (mem_filter.mpr ⟨hn,v⟩)
    simp [discrepancy,seg_short this]
  rw [← w]
  exact sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => abs_nonneg _)

theorem col_box (h : Columns) (a : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ m ∈ region X,
      (∑ n ∈ block X, discrepancy n m) * Real.log X ^ a ≤ 9 * (X:ℝ)^2 := by
  obtain ⟨b,t₀⟩ := eventually_atTop.mp (h (a+1))
  obtain ⟨c,t₁⟩ := eventually_atTop.mp
    (Sampling.log_nat_top.eventually (eventually_ge_atTop ((2:ℝ)^a)))
  filter_upwards [eventually_ge_atTop (2*b+2*c+10)] with X x₀
  intro m v
  have u := mem_Icc.mp v
  have s := t₀ m (by omega)
  have t := t₁ m (by omega)
  have o : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have l : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have v₁ : 0 ≤ Real.log m := (show (0:ℝ) ≤ 2^a by positivity).trans t
  have v₂ : Real.log X ≤ 2*Real.log m := by
    have f : X ≤ m^2 := by
      have f₁ : X ≤ 3*m := by omega
      have f₂ : 3 ≤ m := by omega
      exact f₁.trans (by nlinarith)
    have z := Real.log_le_log o (show (X:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast f)
    simpa [Real.log_pow] using z
  have v₃ : Real.log X ^ a ≤ Real.log m ^ (a+1) := by
    refine (pow_le_pow_left₀ l v₂ a).trans ?_
    rw [mul_pow,pow_succ,mul_comm (Real.log m ^ a)]
    exact mul_le_mul_of_nonneg_right t (pow_nonneg v₁ a)
  have b₀ : 0 ≤ column m := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ column m * Real.log m ^ (a+1) := mul_le_mul
      (row_to_col (by omega) _) v₃ (by positivity) b₀
    _ ≤ _ := s.trans ((pow_le_pow_left₀ (by positivity)
      (show (m:ℝ) ≤ 3*X by exact_mod_cast u.2) 2).trans_eq (by ring))

theorem mean_box (h : Columns) (a : ℕ) :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ block X, average X n) * Real.log X ^ a ≤
      36 * (X:ℝ)^3 := by
  filter_upwards [col_box h a, eventually_ge_atTop (1:ℕ)] with X w u
  have e : ((region X).card:ℝ) ≤ 4*X := by
    exact_mod_cast (show (region X).card ≤ 4*X by unfold region;rw [Nat.card_Icc];omega)
  unfold average
  rw [sum_comm,sum_mul]
  refine (sum_le_sum w).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 9 * (X:ℝ)^2)).trans_eq (by ring)

def exceptional (X b : ℕ) :=
  (block X).filter (fun n => ∃ m : ℕ, (X:ℝ) / Real.log X ^ b < discrepancy n m)

theorem forced {b : ℕ} (u : 2 ≤ X) (l : 1 ≤ Real.log X)
    (h : n ∈ exceptional X b) :
    (X:ℝ)^2 ≤ 40 * average X n * Real.log X ^ (2*b+2) := by
  obtain ⟨e,m,z⟩ := mem_filter.mp h
  have v := mem_block.mp e
  have g := (maximal v.1 v.2.1 m).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cap_box l v.1 v.2.1 u) (by norm_num : (0:ℝ) ≤ 8))
      (avg_nonneg X n))
  have h₀ := zero_lt_one.trans_le l
  have f := (div_lt_iff₀ (by positivity : 0 < Real.log X ^ b)).mp z
  refine (pow_le_pow_left₀ (by positivity) f.le 2).trans ?_
  rw [mul_pow,pow_add,Nat.mul_comm 2 b,pow_mul]
  exact (mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans_eq (by ring)

theorem all_cutoffs (h : Columns) (a b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((exceptional X b).card:ℝ) ≤ X / Real.log X ^ a := by
  filter_upwards [mean_box h (2*b+2+a+1),eventually_ge_atTop (2:ℕ),
    Sampling.log_nat_top.eventually (eventually_ge_atTop 1440)] with X v u l
  have h₁ : 1 ≤ Real.log X := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have x₀ : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have f : ((exceptional X b).card:ℝ) * (X:ℝ)^2 ≤
      40*(∑ n ∈ block X, average X n)*Real.log X ^ (2*b+2) := by
    have p := sum_le_sum (fun _ hn => forced (b:=b) u h₁ hn)
    rw [sum_const,nsmul_eq_mul,← sum_mul,← mul_sum] at p
    exact p.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n _ _ => avg_nonneg X n)) (by norm_num)) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)^2 * Real.log X by positivity)
  have f₁ := mul_le_mul_of_nonneg_right f
    (show 0 ≤ Real.log X ^ a * Real.log X by positivity)
  rw [pow_succ,pow_add] at v
  linarith only [f₁,v,mul_le_mul_of_nonneg_left l (pow_nonneg x₀.le 3)]

#print axioms mean_box
#print axioms all_cutoffs

end ZwsAudit.Windows
end
