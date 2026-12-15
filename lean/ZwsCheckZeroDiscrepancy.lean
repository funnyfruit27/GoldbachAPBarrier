import ZwsCheckZeroMass

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def diff (n Q p : ℕ) := theta p - model n Q p
def wide (Q : ℕ) (K y : ℝ) := K + 2 * (Q:ℝ)^3 * y
def narrow (n Q : ℕ) (y : ℝ) := (n:ℝ) * (y * (y / Q))
def box (a b d : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ Ioc a b, if d ∣ n-p then w p else 0
def Rows (n a b : ℕ) (w : ℕ → ℝ) (x y : ℝ) : Prop :=
  ∀ j, a ≤ j → j ≤ b → ∀ d, 1 ≤ d → d ≤ a → |box a j d w n| ≤ x + y/d

theorem diff_off (Q : ℕ) (hw : Window n a b) (hp : p ∈ Ioc a b)
    (hu : ¬p.Coprime n) : diff n Q p = 0 := by
  have hf : ¬p.Prime := fun h => hu (sample_good hw (mem_filter.mpr ⟨hp,h⟩))
  simp [diff,theta,hf,model_off Q hu]

theorem diff_box (n Q a b e : ℕ) : box a b e (diff n Q) n =
    AP n (samples a b) logWeight e - AP n (Ioc a b) (model n Q) e := by
  simp only [box,AP,samples,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [diff,theta,logWeight]
  split_ifs <;> ring

theorem good_diff (hz : Restrict n y) (hw : Window n a b)
    (hr : GoodRows n a b K) (hQ : 1 ≤ Q) :
    Rows n a b (diff n Q) (wide Q K y) (narrow n Q y) := by
  intro j hj hh d hd hb
  have hw' : Window n a j := { hw with sorted := hj, upper := hh.trans hw.upper }
  rw [diff_box,wide,narrow,add_assoc]
  refine (abs_sub_le _ (expected a j * localMass n d) _).trans
    (add_le_add (hr j hj hh d hd hb) ?_)
  rw [abs_sub_comm]
  exact model_accuracy hz hw' hd (hb.trans (hw.sorted.trans hw.ab.2.2)) hQ

def weighted (n a b d : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ Ioc a b, logGap n p * (if d ∣ n-p then w p else 0)

theorem weighted_bound (hw : Window n a b) (hr : Rows n a b w x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 1 ≤ d) (hu : d ≤ a) :
    |weighted n a b d w| ≤ Real.log n * (x+y/d) := by
  have ht (j : ℕ) (hi : a ≤ j) (hj : j ≤ b) :
      |∑ p ∈ Ioc a j, if d ∣ n-p then w p else 0| ≤ x+y/d := hr j hi hj d hd hu
  exact (diminishing hw.sorted (fun _ _ _ hij hj => gap_anti hw hij hj)
    (gap_range hw le_rfl).1 ht).trans
    (mul_le_mul_of_nonneg_right (gap_range hw hw.sorted).2 (by positivity))

def gain (n a b d u : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ Ioc a b, w p * column (n-p) d u

theorem gain_eq (n a b d u : ℕ) (w : ℕ → ℝ) :
    gain n a b d u w = weighted n a b d w - Real.log d * box a b d w n -
      ∑ s ∈ Icc 1 u, Λ s * box a b (d*s) w n := by
  unfold gain column
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · rw [weighted,box,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : d ∣ n-p <;> simp [hp,logGap]; ring
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [box,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : d*s ∣ n-p <;> simp [hp,mul_comm]

#print axioms good_diff
#print axioms weighted_bound
#print axioms gain_eq

end ZwsAudit.Zero
end
