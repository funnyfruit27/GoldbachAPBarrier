import ZwsCheckFactors

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! Each rough balanced semiprime has a unique smaller prime label. -/

def family (X r : ℕ) := (box (X/r:ℝ)).image (fun s : ℕ => r*s)
def products (X : ℕ) := (factors X).biUnion (family X)

theorem box_geom (z : r∈factors X) (t : s ∈ box (X/r:ℝ)) :
    s.Prime ∧ 3*X < r*s ∧ r*s ≤ 5*X ∧ r < s := by
  obtain ⟨a₁,x₁,x₂⟩ := (in_box (by positivity)).mp t
  have r₁ := (factor_spec z).1
  have q₁ : 0 < (r:ℝ) := by exact_mod_cast r₁.pos
  rw [←mul_div_assoc,div_lt_iff₀ q₁,mul_comm (s:ℝ)] at x₁
  rw [←mul_div_assoc,le_div_iff₀ q₁,mul_comm (s:ℝ)] at x₂
  have u : 3*X < r*s := by exact_mod_cast x₁
  have v : r*s ≤ 5*X := by exact_mod_cast x₂
  refine ⟨a₁,u,v,?_⟩
  have h := root_bound z
  rw [sq] at h
  exact lt_of_mul_lt_mul_left (by omega : r*r < r*s) (Nat.zero_le _)

theorem unique_factor (h₁ : r.Prime) (_h₂ : s.Prime) (g₁ : p.Prime) (g₂ : q.Prime)
    (l : r < s) (j : p < q) (e : r*s=p*q) : r=p := by
  rcases h₁.dvd_mul.mp (e ▸ dvd_mul_right r s : r ∣ p*q) with h|h
  · exact ((Nat.dvd_prime g₁).mp h).resolve_left h₁.ne_one
  · have y₁ := ((Nat.dvd_prime g₂).mp h).resolve_left h₁.ne_one
    rw [← y₁,mul_comm p] at e
    have y₂ := Nat.eq_of_mul_eq_mul_left h₁.pos e
    omega

theorem disjoint_families (X : ℕ) : Set.PairwiseDisjoint (factors X) (family X) := by
  intro r u p v w
  refine Finset.disjoint_left.mpr ?_
  intro m x₁ x₂
  obtain ⟨s,z,h⟩ := mem_image.mp x₁
  obtain ⟨q,o,g⟩ := mem_image.mp x₂
  obtain ⟨a₁,_,_,b₁⟩ := box_geom u z
  obtain ⟨a₂,_,_,b₂⟩ := box_geom v o
  exact w (unique_factor (factor_spec u).1 a₁ (factor_spec v).1 a₂ b₁ b₂ (h.trans g.symm))

theorem card_products (X : ℕ) :
    ((products X).card:ℝ) = ∑ r ∈ factors X, ((box (X/r:ℝ)).card:ℝ) := by
  rw [products,card_biUnion (disjoint_families X),Nat.cast_sum]
  refine sum_congr rfl fun r h => ?_
  have z : Function.Injective (fun s : ℕ => r*s) :=
    fun _ _ eq => Nat.eq_of_mul_eq_mul_left (factor_spec h).1.pos eq
  rw [family,card_image_of_injective _ z]

theorem clean (g : m ∈ products X) :
    3*X < m ∧ m ≤ 5*X ∧
    ∃ r s : ℕ, r∈factors X ∧ r.Prime ∧ s.Prime ∧ r<s ∧ m=r*s := by
  obtain ⟨r,u,w⟩ := mem_biUnion.mp g
  obtain ⟨s,v,rfl⟩ := mem_image.mp w
  obtain ⟨a₁,x₁,x₂,t⟩ := box_geom u v
  exact ⟨x₁,x₂,r,s,u,(factor_spec u).1,a₁,t,rfl⟩

#print axioms card_products
#print axioms clean

end ZwsAudit
end
