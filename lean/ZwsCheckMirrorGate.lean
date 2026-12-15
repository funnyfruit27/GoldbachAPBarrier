import ZwsCheckMirrorIndependent

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/-- This conditional obstruction counts coordinates of an additive
minor-arc form. The functions are not Hardy eigenvectors. -/
theorem many_independent (C : ℕ) {δ : ℝ} (u : 0 < ε) (r : δ+ε < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ Real.log n ^ C → ∃ S : Finset (Fin m),
        5000*(ZwsAudit.k n:ℝ) * δ * ((m:ℝ) - S.card) ≤ m ∧
        LinearIndependent ℂ (fun i : S => outputs n m D i) ∧
        ∀ z : Fin m → ℂ, (∀ i ∉ S, z i=0) → strong n m D (1-δ-ε) z := by
  filter_upwards [prime_directions C δ u] with D h
  filter_upwards [h,size_m C] with n t b ev s m a y
  let S := (univ : Finset (Fin m)) \ bad n m δ
  obtain ⟨p,q⟩ := t ev s m a y
  have c : (m:ℝ) - S.card = (bad n m δ).card := by
    have j := card_sdiff_add_card_eq_card (subset_univ (bad n m δ))
    rw [card_univ,Fintype.card_fin] at j
    rw [sub_eq_iff_eq_add,add_comm]
    exact_mod_cast j.symm
  have z (v : Fin m → ℂ) (w : ∀ i ∉ S, v i=0) : strong n m D (1-δ-ε) v :=
    q v (fun i hi => w i (fun g => (mem_sdiff.mp g).2 hi))
  exact ⟨S,by rw [c];exact p,independent_on a (b m y) (by linarith only [r]) S z,z⟩

theorem one_prime_direction :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    (∃ z : Fin (ZwsAudit.k n) → ℂ, ¬strong n (ZwsAudit.k n) D (999/1000) z) →
    threshold n < centralMass n := by
  filter_upwards [prime_k] with D h
  filter_upwards [h] with n p ev g
  obtain ⟨z,e⟩ := g
  exact lt_of_not_ge fun s => e ((p ev s).2 z)

/-- Conditional route to the *unchanged* platform statement by exclusion.
The existence of a violating direction is an explicit, open hypothesis. -/
theorem original_of_one_prime_direction :
    ∀ᶠ D : ℕ in atTop, (∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      ∃ z : Fin (ZwsAudit.k n) → ℂ, ¬strong n (ZwsAudit.k n) D (999/1000) z) → Original := by
  filter_upwards [one_prime_direction] with D h w
  obtain ⟨d,t⟩ := eventually_atTop.mp (h.and w)
  refine ⟨twin_converges,positive_mass,d,?_⟩
  intro N _ hn ev _ g m
  obtain ⟨a,b⟩ := t N hn
  exact False.elim ((a ev (b ev g)).not_ge m)

#print axioms many_independent
#print axioms one_prime_direction
#print axioms original_of_one_prime_direction

end ZwsAudit.Mirror
end
