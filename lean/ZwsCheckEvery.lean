import ZwsCheckConnect
import ZwsCheckClean

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- Genuine, unequal prime pairs throughout. No local or global GRH is assumed. -/
theorem regular_almost_all (a b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      S ⊆ block X ∧ (S.card:ℝ) ≤ X / Real.log X ^ a ∧
      ∀ n ∈ block X, n ∉ S → Regular n (X/Real.log X ^ b) := by
  filter_upwards [cutoff_count a (b+1),regular_of_good b] with X h w
  exact ⟨exceptional X (b+1),filter_subset _ _,h,w⟩

def actualPairs (n a b : ℕ) :=
  (Ioc a b).filter (fun p => p.Prime ∧ (n-p).Prime ∧ p ≠ n-p)

theorem sum_actual (n a b : ℕ) : (∑ p ∈ Ioc a b, actual n p) =
    ∑ p ∈ actualPairs n a b, Real.log p * Real.log (n-p : ℕ) := by
  rw [actualPairs,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases x : i = n-i
  · rw [actual,ite_eq_left x,ite_eq_right (by tauto : ¬ (i.Prime ∧ (n-i).Prime ∧ i ≠ n-i))]
  · by_cases u : i.Prime <;> by_cases v : (n-i).Prime <;> simp [actual,theta,x,u,v]

theorem all_intervals (A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      S ⊆ block X ∧ (S.card:ℝ) ≤ X / Real.log X ^ A ∧
      ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n → n ∉ S →
      ∀ a b : ℕ, a ≤ b → b < n →
      |(∑ p ∈ actualPairs n a b, Real.log p * Real.log (n-p : ℕ)) -
        sigma n * ((b-a:ℕ):ℝ)| ≤ sigma n * X / Real.log X ^ B := by
  filter_upwards [regular_almost_all A B] with X h
  obtain ⟨S,x,y,z⟩ := h
  refine ⟨S,x,y,?_⟩
  intro n u v e o a b f g
  have r := z n (mem_block.mpr ⟨u,v,e⟩) o a b f g
  have t := singularSeries_pos n
  rw [← sum_actual,sigma_eq,show ∀ x y : ℝ, x - singularSeries n * y =
      singularSeries n * (x / singularSeries n - y) from
    fun x y => by field_simp,abs_mul,abs_of_pos t,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left r t.le

theorem allowance (h : n ∈ block X) (l : 2 ≤ Real.log X) (u : 2 ≤ X) :
    X/Real.log X ^ 2 ≤ n / Real.log n := by
  have e := mem_block.mp h
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have j : (X:ℝ) ≤ n := by exact_mod_cast e.1
  have z : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have b := Real.log_le_log z j
  have c := Real.log_le_log a (show (n:ℝ) ≤ (X:ℝ)^2 by
    exact_mod_cast e.2.1.trans (by nlinarith))
  rw [Real.log_pow] at c
  push_cast at c
  have l₀ : 0 < Real.log X := by linarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  exact mul_le_mul j (by nlinarith only [c,l]) (by linarith) a.le

#print axioms regular_almost_all
#print axioms all_intervals

end ZwsAudit.Windows
end
