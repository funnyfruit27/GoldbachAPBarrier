import ZwsCheckHingeLargest
import ZwsCheckHingeMiss

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def outside (n a b : ℕ) (t x : ℝ) :=
  (rough n a b t).filter (fun p => 1-x ≤ coordinate n (topFactor (n-p)))

def balanced (n a b : ℕ) (t x : ℝ) :=
  (rough n a b t).filter (fun p => ¬1-x ≤ coordinate n (topFactor (n-p)))

def triples (n a b : ℕ) (t x : ℝ) :=
  (outside n a b t x).filter fun p => (rest (n-p)).Prime

def prime3 (n a b : ℕ) (t x : ℝ) :=
  ∑ p ∈ triples n a b t x, logWeight p * logWeight (rest (n-p))

def balancedMass (n a b : ℕ) (t x y : ℝ) :=
  total n (balanced n a b t x) (spline x y) / spanFactor x y

theorem outside_sum (hw : Window n a b) (hxy : band x y) (t : ℝ) :
    total n (outside n a b t x) (spline x y) = spanFactor x y * prime3 n a b t x := by
  have hl : 0 < Real.log n := by linarith only [hw.high]
  rw [total,prime3,triples,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨h1,he⟩ := mem_filter.mp hp
  obtain ⟨h2,_,hs,hn⟩ := rough_mem.mp h1
  have hm := (inside hw h2).1
  rw [mul_left_comm,outside_exact hxy hl hm hn hs (Nat.sub_le _ _) he,mul_left_comm,theta]
  split <;> simp [logWeight]

theorem split_exact (hw : Window n a b) (hxy : band x y) (t : ℝ) :
    hull n a b t x y = prime3 n a b t x + balancedMass n a b t x y := by
  have h : total n (rough n a b t) (spline x y) =
      total n (outside n a b t x) (spline x y) + total n (balanced n a b t x) (spline x y) := by
    unfold outside balanced total
    rw [← mul_add,sum_filter_add_sum_filter_not]
  rw [hull,h,outside_sum hw hxy,add_div,mul_div_cancel_left₀ _ (spanFactor_pos hxy).ne']
  rfl

theorem prime3_nn (hw : Window n a b) (t x : ℝ) : 0 ≤ prime3 n a b t x := by
  refine sum_nonneg fun p hp => ?_
  obtain ⟨hs,hp'⟩ := mem_filter.mp hp
  have he := (rough_mem.mp (mem_filter.mp hs).1).1
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (inside hw he).2.2.1))
    (Real.log_nonneg (by exact_mod_cast hp'.pos))

theorem split_forced (g : Global) (hxy : band x y) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      |prime3 n (n/2) (5*n/8) t x + balancedMass n (n/2) (5*n/8) t x y - bench n|
        < ε * bench n := by
  obtain ⟨δ,h1,h2,hh⟩ := forced_mass g hxy he
  refine ⟨δ,h1,h2,fun t ht hu => ?_⟩
  filter_upwards [hh t ht hu,whole_window] with n hn hw ev hm
  rw [← split_exact (hw ev).1 hxy]
  exact hn ev hm

#print axioms split_exact
#print axioms split_forced

end ZwsAudit.Hinge
end
