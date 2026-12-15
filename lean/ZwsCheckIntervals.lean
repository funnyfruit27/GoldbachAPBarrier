import ZwsCheckColumn

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- Prefix errors are half sums or half differences of the whole row and
one truncated row. Hence the same set of good n controls every interval. -/
variable {a b : ℕ}

def first (n a : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Icc 1 (n-1), if i≤a then f i else 0

theorem row_symmetry (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 (n-1), f (n-i)) = ∑ i ∈ Icc 1 (n-1), f i := by
  have g {i : ℕ} (h : i ∈ Icc 1 (n-1)) : n-i ∈ Icc 1 (n-1) := by
    have := mem_Icc.mp h
    exact mem_Icc.mpr (by omega)
  have w {i : ℕ} (h : i ∈ Icc 1 (n-1)) : n-(n-i)=i := by
    have := mem_Icc.mp h
    omega
  exact sum_bij' (fun i _ => n-i) (fun i _ => n-i) (fun _ h => g h) (fun _ h => g h)
    (fun _ h => w h) (fun _ h => w h) (fun _ _ => rfl)

theorem double_first (n a : ℕ) (f : ℕ → ℝ)
    (h : ∀ i ∈ Icc 1 (n-1), f (n-i)=f i) :
    2 * first n a f = (∑ i ∈ Icc 1 (n-1), f i) +
      (if n ≤ 2*a then ∑ i ∈ segment n a, f i
                   else -∑ i ∈ segment n (n-a-1), f i) := by
  have eq (u : ℕ) : ∑ i ∈ segment n u, f i =
      ∑ i ∈ Icc 1 (n-1), if i ≤ u ∧ n-i ≤ u then f i else 0 := by
    rw [← sum_filter]
    suffices e : segment n u = (Icc 1 (n-1)).filter (fun i => i ≤ u ∧ n-i ≤ u) by rw [e]
    ext i
    rw [mem_seg,mem_filter,mem_Icc]; omega
  have g := row_symmetry n (fun i => if i≤a then f i else 0)
  rw [two_mul,first,eq,eq]
  conv_lhs => rhs;rw [← g]
  rw [← sum_add_distrib]
  split
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [h i hi]
    split_ifs <;> first | omega | ring
  · rw [← sum_neg_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have v := mem_Icc.mp hi
    rw [h i hi]
    split_ifs <;> first | omega | ring

theorem local_symmetry (n : ℕ) (i : ℕ) (u : i ∈ Icc 1 (n-1)) :
    localTerm n (n-i) = localTerm n i := by
  have z := mem_Icc.mp u
  simp only [localTerm,coeff,show n-(n-i)=i by omega,mul_comm]

theorem whole (n : ℕ) : segment n n = Icc 1 (n-1) := by
  ext i
  rw [mem_seg,mem_Icc];omega

theorem first_bound (h : ∀ m, discrepancy n m ≤ t) (a : ℕ) :
    |first n a (localTerm n)| ≤ t := by
  have v := h n
  rw [discrepancy,whole] at v
  have u := double_first n a _ (local_symmetry n)
  have w : |2 * first n a (localTerm n)| ≤ t + t := by
    rw [u]
    refine (abs_add_le _ _).trans (add_le_add v ?_)
    split
    · exact h _
    · rw [abs_neg];exact h _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at w
  linarith only [w]

theorem delta_first (u : a ≤ b) (v : b < n) (f : ℕ → ℝ) :
    (∑ i ∈ Ioc a b, f i) = first n b f - first n a f := by
  have eq : (∑ i ∈ Ioc a b, f i) =
      ∑ i ∈ Icc 1 (n-1), if a < i ∧ i ≤ b then f i else 0 := by
    rw [← sum_filter]
    have e : Ioc a b = (Icc 1 (n-1)).filter (fun i => a < i ∧ i ≤ b) := by
      ext i;rw [mem_Ioc,mem_filter,mem_Icc];omega
    rw [e]
  rw [eq,first,first,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | ring

theorem uniform_interval (h : ∀ m, discrepancy n m ≤ t) (u : a ≤ b) (v : b<n) :
    |(∑ p ∈ Ioc a b, coeff n p) / singularSeries n - ((b-a:ℕ):ℝ)| ≤ 2*t := by
  have w := abs_sub (first n b (localTerm n)) (first n a (localTerm n))
  have w' := w.trans (add_le_add (first_bound h b) (first_bound h a))
  rw [←delta_first u v] at w'
  simpa only [localTerm,sum_sub_distrib,← Finset.sum_div,sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Ioc,two_mul] using w'

#print axioms double_first
#print axioms uniform_interval

end ZwsAudit.Windows
end
