import ZwsCheckBalanceConstruction

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem gap_pos (hw : Window n a b) (hp : p ∈ samples a b) : 0 < n-p := by
  have := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have := hw.upper
  have := hw.large
  omega

theorem multi_count (hw : Window n a b) (d : ℕ) :
    (((samples a b).filter (fun p => d ∣ n-p)).card:ℝ) ≤ (n:ℝ) / d := by
  have hs : ((samples a b).filter (fun p => d ∣ n-p)).card ≤
      ((range n).filter (fun p => d ∣ p+1)).card := by
    refine card_le_card_of_injOn (fun p => n-p-1) ?_ ?_
    · intro p hp
      obtain ⟨he,hc⟩ := mem_filter.mp hp
      have := gap_pos hw he
      change n-p-1 ∈ (range n).filter (fun p => d ∣ p+1)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel this]⟩
    · intro p hp q hq he
      have h1 := gap_pos hw (mem_filter.mp hp).1
      have h2 := gap_pos hw (mem_filter.mp hq).1
      change n-p-1 = n-q-1 at he
      omega
  rw [Nat.card_multiples] at hs
  refine (Nat.cast_le.mpr hs).trans ?_
  by_cases hd : d = 0
  · simp [hd]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < d)]
  exact_mod_cast Nat.div_mul_le_self n d

def envelope (D : ℕ) (w : ℕ → ℝ) (s m : ℕ) :=
  ∑ d ∈ Icc 1 D, if d*s ∣ m then |w d| else 0

theorem env_nonneg (D : ℕ) (w : ℕ → ℝ) (s m : ℕ) : 0 ≤ envelope D w s m :=
  sum_nonneg fun _ _ => by split <;> simp

theorem env_dominates (hs : s ∣ m) (D : ℕ) (w : ℕ → ℝ) :
    |profile D w (m/s)| ≤ envelope D w s m := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  by_cases hh : d*s ∣ m
  · simp [hh,(swap_condition hs).mpr hh]
  simp [hh,mt (swap_condition hs).mp hh]

theorem env_sum (hw : Window n a b) (w : ℕ → ℝ) (D s : ℕ) :
    (∑ p ∈ samples a b, envelope D w s (n-p)) ≤
      ((n:ℝ)/s) * ∑ d ∈ Icc 1 D, |w d| / (d:ℝ) := by
  unfold envelope
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (multi_count hw (d*s)) (abs_nonneg _)).trans ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

#print axioms multi_count
#print axioms env_nonneg
#print axioms env_dominates
#print axioms env_sum

end ZwsAudit.Balance
end
