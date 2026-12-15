import ZwsCheckSieveCritical

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ}

def surplus (n a b : ℕ) (P : Finset ℕ) :=
  ((oddSide n a b P).card:ℝ) - (compounds n a b P).card

theorem surplus_eq (n a b : ℕ) (P : Finset ℕ) :
    surplus n a b P = ((primeSide n a b P).card:ℝ) := by
  rw [surplus, ← split_count, add_sub_cancel_right]

theorem genuine_eq (hw : Upper n a b) (hl : Real.log n < (n:ℝ)/3)
    (hP : P ⊆ head (Real.log n)) : primeSide n a b P = genuine n a b := by
  refine Subset.antisymm (primes_sub _ _ _ _) ?_
  intro p hp
  obtain ⟨ht,hpr⟩ := mem_filter.mp hp
  have hD : highCut n 1 < (n:ℝ)/3 := by simpa [highCut] using hl
  have hs : survives (head (Real.log n)) (n-p) := by
    have h : survives (highSet n 1) (n-p) := (mem_filter.mp (genuine_sub hw hD hp)).2
    simpa [highSet,highCut] using h
  have hz : shifted n p = -1 := by
    rw [shifted,ArithmeticFunction.liouville_apply hpr.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hpr]
    norm_num
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨ht,fun q hq => hs q (hP hq)⟩,hz⟩,hpr⟩

theorem surplus_exact :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Upper n a b →
      ∀ P ⊆ head (Real.log n), surplus n a b P = ((genuine n a b).card:ℝ) := by
  filter_upwards [tiny_modulus 1] with n hn
  intro a b hw P hP
  rw [surplus_eq,genuine_eq hw (by simpa using hn) hP]

def countLine (n : ℕ) := sigma n * n / (70000 * (ZwsAudit.k n:ℝ) * Real.log n ^ 2)

theorem surplus_cap (hl : 10 ≤ Real.log n) (hc : centralMass n ≤ threshold n)
    (hw : Upper n a b) (P : Finset ℕ) : surplus n a b P ≤ countLine n := by
  rw [surplus_eq]
  refine (Nat.cast_le.mpr (card_le_card (primeSide_sub hw P))).trans ?_
  have hk := kp n
  have hp : 0 < Real.log n := by linarith
  rw [countLine,le_div_iff₀ (by positivity)]
  have h := central_hits (by have := hw.1.large; omega) hl hc
  linarith only [h]

theorem original_of_surplus (h : ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    ∃ a b : ℕ, Upper n a b ∧ ∃ P : Finset ℕ, countLine n < surplus n a b P) : Original := by
  apply goal_of_escape
  filter_upwards [h, logNatTop.eventually (eventually_ge_atTop 10)] with n hn hl
  intro he hg
  obtain ⟨a,b,hu,P,hP⟩ := hn he hg
  exact lt_of_not_ge fun hc => hP.not_ge (surplus_cap hl hc hu P)

#print axioms surplus_exact
#print axioms surplus_cap
#print axioms original_of_surplus

end ZwsAudit.Sieve
end
