import ZwsCheckMirrorPrime

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def region (n D : ℕ) := minorArcs (majorCut D n) ((n:ℝ)/majorCut D n)
def outputs (n m D : ℕ) (i : Fin m) (x : region n D) :=
  primeWave n (bar n m i 1) x

theorem packet_wave (n m : ℕ) (z : Fin m → ℂ) (x : ℝ) :
    primeWave n (packet n m z) x = ∑ i, z i * primeWave n (bar n m i 1) x := by
  unfold primeWave wave expSum liftθ packet
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold bar
  split <;> ring

theorem no_null (a : 1 ≤ m) (b : 16*m ≤ n) {z : Fin m → ℂ}
    (x : 0<t) (s : strong n m D t z)
    (g : ∀ α ∈ region n D, primeWave n (packet n m z) α = 0) : z=0 := by
  have u : primeMinor n (majorCut D n) (packet n m z) = 0 := by
    unfold primeMinor minorArcIntegral
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α ha => ?_
    rw [productθ,g _ ha,zero_mul,zero_mul]
  unfold strong at s
  rw [u,Complex.zero_re,neg_zero] at s
  by_contra w
  have v := strength_pos w
  have h : 0 < (width n m:ℝ) := by exact_mod_cast width_pos a b
  have r := singularSeries_pos n
  exact s.not_gt (by positivity)

theorem independent_on (a : 1 ≤ m) (b : 16*m ≤ n) (u : 0<t) (S : Finset (Fin m))
    (g : ∀ z : Fin m → ℂ, (∀ i ∉ S, z i = 0) → strong n m D t z) :
    LinearIndependent ℂ (fun i : S => outputs n m D i) := by
  rw [Fintype.linearIndependent_iff]
  intro v w i
  let z : Fin m → ℂ := fun j => if h : j ∈ S then v ⟨j,h⟩ else 0
  have h (j : Fin m) (d : j ∉ S) : z j = 0 := by simp [z,d]
  have e (α : ℝ) (hα : α ∈ region n D) : primeWave n (packet n m z) α = 0 := by
    let p := fun j : Fin m => z j * primeWave n (bar n m j 1) α
    have c := congrFun w ⟨α,hα⟩
    rw [Finset.sum_apply,Pi.zero_apply] at c
    simp only [Pi.smul_apply,smul_eq_mul,outputs] at c
    rw [packet_wave]
    change ∑ j, p j = 0
    rw [←sum_subset (subset_univ S) (fun j _ h' => by simp [p,h j h'])]
    rw [←Finset.sum_attach S p]
    change ∑ j : S, p j.val = 0
    simpa [p,z] using c
  have h₁ := no_null a b u (g z h) e
  simpa [z] using congrFun h₁ i.val

theorem independent_k :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      LinearIndependent ℂ (outputs n (ZwsAudit.k n) D) ∧
      ∀ z : Fin (ZwsAudit.k n) → ℂ, strong n (ZwsAudit.k n) D (999/1000) z := by
  filter_upwards [prime_k] with D h
  filter_upwards [h] with n h ev w
  obtain ⟨a,b⟩ := h ev w
  refine ⟨Fintype.linearIndependent_iff.mpr ?_,b⟩
  intro z u i
  have g : ∀ α ∈ region n D, primeWave n (packet n (ZwsAudit.k n) z) α = 0 := by
    intro α hα
    have c := congrFun u ⟨α,hα⟩
    rw [Finset.sum_apply,Pi.zero_apply] at c
    simpa only [packet_wave,Pi.smul_apply,smul_eq_mul,outputs] using c
  exact congrFun (no_null (le_max_left _ _) a (by norm_num) (b z) g) i

#print axioms independent_on
#print axioms independent_k

end ZwsAudit.Mirror
end
