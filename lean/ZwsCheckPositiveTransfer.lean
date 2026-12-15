import ZwsCheckPositiveStable

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {P : Finset ℕ} {J : Finset (Finset ℕ)}

theorem link_nn (n a b u r : ℕ) : 0 ≤ link n a b u r := by
  unfold link Zero.row
  exact sum_nonneg fun s _ => mul_nonneg (theta_nn (n-r*s)) (theta_nn s)

theorem ideal_nn (hn : 2 ≤ n) (ev : Even n) (hr : 1 ≤ r) (a b u : ℕ) :
    0 ≤ ideal n a b u r := by
  rw [ideal]
  split
  · have h' := hn.trans (Nat.le_mul_of_pos_right n hr)
    have hs := one_le_goldbachBinarySingularSeries_of_even (ev.mul_right r) h'
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs)
  exact le_rfl

theorem real_upper (hw : Window n a b) (hu : 1 ≤ u)
    (h : stable u F) (he : ∀ r, 0 ≤ F r) :
    realSum n a b u F ≤ Real.log n * (∑ p ∈ samples a b, logWeight p * F (n-p)) := by
  rw [exchange_stable hw hu h,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',-⟩ := mem_filter.mp hp
  have hp'' := (mem_Ioc.mp hp').2.trans hw.upper
  have hn := hw.large
  have hr := largeLog_le u (by omega : 0 < n - p) (Nat.sub_le n p)
  linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg
    (show 0 ≤ logWeight p from Real.log_natCast_nonneg p) (he (n-p)))]

theorem sift_bound (hw : Window n a b) (hu : 1 ≤ u)
    (hp : ∀ q ∈ P, q ≤ u ∧ Nat.Prime q) :
    realSum n a b u (survivesAt P) ≤ Real.log n * sift n (samples a b) P logWeight := by
  rw [sift_expand]
  apply real_upper hw hu (stable_survives hp)
  intro r
  rw [survivesAt,mass_flag]
  split <;> norm_num

theorem removed (hw : Window n a b) (hu : 1 ≤ u)
    (hp : ∀ q ∈ P, q ≤ u ∧ Nat.Prime q)
    (hj : ∀ S ∈ J, S ⊆ P) (hx : ∀ r, survivesAt P r ≤ major J r) :
    realSum n a b u (major J) - realSum n a b u (survivesAt P) ≤
      Real.log n * (approx n (samples a b) J logWeight - sift n (samples a b) P logWeight) := by
  have he : stable u (fun r => major J r - survivesAt P r) := fun r s hs h' =>
    congrArg₂ (· - ·) (stable_major hp hj r s hs h') (stable_survives hp r s hs h')
  have ht := real_upper hw hu he (fun r => sub_nonneg.mpr (hx r))
  rw [approx_expand _ _ _ (fun S hS q hq => (hp q (hj S hS hq)).2),sift_expand]
  simpa only [realSum,major,survivesAt,sub_mul,mul_sub,sum_sub_distrib] using ht

theorem transport (hw : Window n a b) (hu : 1 ≤ u) (ev : Even n)
    (hp : ∀ q ∈ P, q ≤ u ∧ Nat.Prime q)
    (hj : ∀ S ∈ J, S ⊆ P) (hx : ∀ r, survivesAt P r ≤ major J r) :
    sumForm n a b u (major J) -
        Real.log n * (approx n (samples a b) J logWeight - sift n (samples a b) P logWeight) ≤
      sumForm n a b u (survivesAt P) := by
  have hn : 2 ≤ n := by have := hw.large; omega
  have hi : expSum n a b u (survivesAt P) ≤ expSum n a b u (major J) :=
    sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_right (hx r) (ideal_nn hn ev (mem_Icc.mp hr).1 a b u)
  have hh (f : ℕ → ℝ) :
      sumForm n a b u f = realSum n a b u f - expSum n a b u f := by
    simp only [sumForm,realSum,expSum,difference,mul_sub,sum_sub_distrib]
  rw [hh,hh]
  linarith only [hi,removed hw hu hp hj hx]

#print axioms ideal_nn
#print axioms sift_bound
#print axioms removed
#print axioms transport

end ZwsAudit.Positive
end
