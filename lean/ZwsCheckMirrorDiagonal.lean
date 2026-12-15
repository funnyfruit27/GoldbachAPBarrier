import ZwsCheckMirrorGate

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def pairs (n m : ℕ) (i : Fin m) := ∑ j ∈ bin n m i, theta j * theta (n-j)
def charge (n m D : ℕ) (z : Fin m → ℂ) :=
  -(primeMinor n (majorCut D n) (packet n m z)).re
def scale (n m : ℕ) : ℝ := singularSeries n * width n m

theorem prime_sum (n m : ℕ) (z : Fin m → ℂ) :
    primeFull n (packet n m z) = ∑ i, ‖z i‖^2 * pairs n m i :=
  scan n m z (fun i => theta i * theta (n-i))

def close_form (n m D : ℕ) (ε : ℝ) : Prop :=
  ∀ z : Fin m → ℂ,
    |charge n m D z - (scale n m * strength m z - ∑ i, ‖z i‖^2 * pairs n m i)| ≤
      ε * scale n m * strength m z

/-- The main term is diagonal on the physical bins and the operator error
is uniform in the test vector. -/
theorem diagonal (u : 0 < ε) (C : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ Real.log n ^ C → close_form n m D ε := by
  filter_upwards [weighted_prime u (2*C+1)] with D h
  filter_upwards [h,size_m C,Sampling.log_nat_top.eventually (eventually_ge_atTop 64)]
    with n y g l ev m a s z
  have q := y ev _ (packet_support n m z) (tame_packet l a (g m s) s z)
  rw [power_packet,prime_sum,show strength m z * width n m = (width n m:ℝ) * strength m z
    by ring] at q
  simpa only [charge,scale,mul_assoc] using q

def escape (n m D : ℕ) (δ : ℝ) : Prop := ∃ z : Fin m → ℂ,
  charge n m D z < (1-δ) * scale n m * strength m z

theorem escaping_bin {δ : ℝ} (u : close_form n m D ε) (e : escape n m D δ) :
    ∃ i, (δ-ε) * scale n m < pairs n m i := by
  by_contra! w
  obtain ⟨z,v⟩ := e
  have h : ∑ i, ‖z i‖^2 * pairs n m i ≤ strength m z * ((δ-ε) * scale n m) := by
    unfold strength
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (w i) (sq_nonneg _)
  linarith only [h,(abs_le.mp (u z)).1,v]

theorem bin_escapes {δ : ℝ} (u : close_form n m D ε) {i : Fin m}
    (g : (δ+ε) * scale n m < pairs n m i) : escape n m D δ := by
  let z : Fin m → ℂ := fun j => if j=i then 1 else 0
  refine ⟨z,?_⟩
  have s : strength m z = 1 := by
    unfold strength
    rw [sum_eq_single i]
    · simp [z]
    · intro j _ h; simp [z,h]
    · simp
  have v : ∑ j, ‖z j‖^2 * pairs n m j = pairs n m i := by
    rw [sum_eq_single i]
    · simp [z]
    · intro j _ h; simp [z,h]
    · simp
  have r := (abs_le.mp (u z)).2
  rw [v,s] at r
  rw [s]
  linarith only [r,g]

theorem escape_bounds (C : ℕ) (u : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ Real.log n ^ C → ∀ δ : ℝ,
      ((∃ i, (δ+ε)*scale n m < pairs n m i) → escape n m D δ) ∧
      (escape n m D δ → ∃ i, (δ-ε)*scale n m < pairs n m i) := by
  filter_upwards [diagonal u C] with D h
  filter_upwards [h] with n t ev m a y δ
  have g := t ev m a y
  exact ⟨fun ⟨_,w⟩ => bin_escapes g w,escaping_bin g⟩

#print axioms diagonal
#print axioms escaping_bin
#print axioms bin_escapes
#print axioms escape_bounds

end ZwsAudit.Mirror
end
