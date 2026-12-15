import ZwsCheckPass

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- The square of frequencies up to m, with the entire convolution allowed. -/
def segment (n m : ℕ) := (Icc 1 m).filter (fun p => 1 ≤ n-p ∧ n-p ≤ m)

theorem mem_seg : p ∈ segment n m ↔ 1 ≤ p ∧ p ≤ m ∧ 1 ≤ n-p ∧ n-p ≤ m := by
  simp only [segment,mem_filter,mem_Icc,and_assoc]

theorem seg_row (n m : ℕ) : segment n m ⊆ Icc 1 (n-1) := by
  intro i hi
  have := mem_seg.mp hi
  exact mem_Icc.mpr ⟨this.1,by omega⟩

theorem seg_length (n m : ℕ) : (segment n m).card ≤ m := by
  have s : segment n m ⊆ Icc 1 m := filter_subset _ _
  simpa using card_le_card s

theorem seg_length' (n m : ℕ) : (segment n m).card ≤ n := by
  have := card_le_card (seg_row n m)
  simp only [Nat.card_Icc] at this
  omega

theorem seg_short (h : 2*m < n) : segment n m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have := mem_seg.mp hp
  omega

theorem seg_mono (n : ℕ) (v : m ≤ j) : segment n m ⊆ segment n j := by
  intro p hp
  have := mem_seg.mp hp
  exact mem_seg.mpr (by omega)

theorem seg_gap (n : ℕ) (_v : m ≤ j) :
    (segment n j \ segment n m).card ≤ 2 * (j-m) := by
  let R := Ioc m j
  have s : segment n j \ segment n m ⊆ R ∪ R.image (fun i => n-i) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    rw [mem_seg] at a b
    by_cases w : m < p
    · exact mem_union_left _ (mem_Ioc.mpr ⟨w,a.2.1⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n-p,mem_Ioc.mpr (by omega),by omega⟩)
  refine (card_le_card s).trans ((card_union_le ..).trans ?_)
  have h : (R.image (fun i => n-i)).card ≤ R.card := card_image_le
  have : R.card = j-m := Nat.card_Ioc _ _
  omega

def coeff (n p : ℕ) : ℝ := Λ p * Λ (n-p)
def weighted (n m : ℕ) := ∑ i ∈ segment n m, coeff n i
def localTerm (n p : ℕ) := coeff n p / singularSeries n - 1
def discrepancy (n m : ℕ) := |∑ i ∈ segment n m, localTerm n i|
def cap (n : ℕ) : ℝ := Real.log n ^ 2 + 1

theorem disc_eq (n m : ℕ) :
    discrepancy n m =
      |weighted n m - singularSeries n * (segment n m).card| / singularSeries n := by
  rw [discrepancy]
  simp only [localTerm,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← Finset.sum_div,weighted]
  have h := singularSeries_pos n
  rw [show ∀ x : ℝ, |x| / singularSeries n = |x / singularSeries n| from
        fun x => by rw [abs_div,abs_of_pos h]]
  congr 1
  field_simp

theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity

theorem term_bound (v : p ∈ segment n m) : |localTerm n p| ≤ cap n := by
  have t₁ := mem_seg.mp v
  have z := singularSeries_lower n
  have h (i : ℕ) (a : 1 ≤ i) (b : i ≤ n) : Λ i ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast a) (by exact_mod_cast b))
  have w : coeff n p ≤ Real.log n ^ 2 := by
    rw [coeff,sq]
    exact mul_le_mul (h p t₁.1 (by omega)) (h _ t₁.2.2.1 (by omega))
      ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have w₀ : 0 ≤ coeff n p := by unfold coeff; positivity
  have a := (div_le_self w₀ z).trans w
  have b : 0 ≤ coeff n p / singularSeries n :=
    div_nonneg w₀ (singularSeries_pos n).le
  rw [localTerm,cap,abs_le]
  constructor <;> linarith only [a,b,sq_nonneg (Real.log n)]

theorem disc_bounded (n m : ℕ) : discrepancy n m ≤ n * cap n := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun _ h => term_bound h)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast seg_length' n m) (cap_pos n).le

theorem disc_lipschitz (n : ℕ) (u : m ≤ j) :
    discrepancy n m ≤ discrepancy n j + 2 * ((j-m:ℕ):ℝ) * cap n := by
  let f := localTerm n
  let d := segment n j \ segment n m
  have a : |∑ p ∈ d, f p| ≤ 2 * ((j-m:ℕ):ℝ) * cap n := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (fun _ h => term_bound (mem_sdiff.mp h).1)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast seg_gap n u) (cap_pos n).le
  have eq : ∑ p ∈ segment n m, f p = (∑ p ∈ segment n j, f p) - ∑ p ∈ d, f p :=
    eq_sub_of_add_eq (by rw [add_comm]; exact sum_sdiff (seg_mono n u))
  unfold discrepancy
  rw [show ∑ p ∈ segment n m, localTerm n p = _ from eq]
  exact (abs_sub _ _).trans (add_le_add le_rfl a)

#print axioms seg_gap
#print axioms disc_lipschitz

end ZwsAudit.Windows
end
