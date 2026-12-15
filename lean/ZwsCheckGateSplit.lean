import ZwsCheckGateCharge
import ZwsCheckGatePool

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def amount (n : ℕ) (U : Finset ℕ) := log n * ∑ m ∈ U, theta (n-m)

def Input (n : ℕ) := 367/125 * bench n ≤ amount n (pool n)

def Supply := ∀ᶠ n : ℕ in atTop, Even n → Input n

lemma amount_upper (n : ℕ) (U : Finset ℕ) : amount n U ≤ (U.card:ℝ) * log n ^ 2 := by
  have h (m : ℕ) (_hm : m ∈ U) : theta (n-m) ≤ log n :=
    (le_abs_self _).trans (Positive.theta_max (Nat.sub_le _ _))
  have hu := mul_le_mul_of_nonneg_left (sum_le_sum h) (Real.log_natCast_nonneg n)
  rw [sum_const,nsmul_eq_mul] at hu
  exact hu.trans_eq (by ring)

lemma amount_split (n : ℕ) :
    amount n (pool n) = amount n (thin n) + amount n (thick n) + amount n (saved n) := by
  unfold amount thin thick saved
  simp only [sum_filter,← mul_add, ← sum_add_distrib]
  apply congrArg (fun r : ℝ => log n * r)
  apply sum_congr rfl
  intro m _
  by_cases h : Squarefree m
  · rcases le_or_gt m.primeFactorsList.length 3 with h'|h'
    · simp [h,h',show ¬4 ≤ m.primeFactorsList.length by omega]
    · simp [h,not_le.mpr h', show 4 ≤ m.primeFactorsList.length by omega]
  · simp [h]

lemma thick_mid : thick n ⊆ Grid.mid n (1/6) := by
  intro m h
  obtain ⟨hp,hs,_⟩ := mem_filter.mp h
  obtain ⟨hm,h2,_,_,_,_⟩ := pool_info hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,by omega,h2,hs,fun p hq =>
    (factor_floor hp hq).2.le⟩

lemma charge_thick (n : ℕ) : amount n (thick n) ≤ value n (1/6) many := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg n)
  calc
    _ = ∑ m ∈ thick n, many m * theta (n-m) := by
      apply sum_congr rfl
      intro m h
      obtain ⟨hp,_,ht⟩ := mem_filter.mp h
      have hu := at_most_five hp
      rw [many,ite_eq_left (by unfold Grid.rank; omega),one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg thick_mid (by
      intro m _ _
      have hn := Positive.theta_nn (n-m)
      unfold many
      split <;> positivity)

theorem thick_bound (g₀ : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → amount n (thick n) ≤ 609/2000 * bench n := by
  filter_upwards [many_cap g₀] with n h ev
  exact (charge_thick n).trans (h ev)

#print axioms amount_upper
#print axioms amount_split
#print axioms thick_mid
#print axioms charge_thick
#print axioms thick_bound

end ZwsAudit.Gate
end
