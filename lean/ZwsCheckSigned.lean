import ZwsCheckParity
import ZwsCheckOriginal

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Keep the full signed price on the two wings and flip it on the odd
factor counts in the central window. One upper bound on this linear sum
would suffice, with the upper bound taken at the original normalization. -/

def signedLimit (N : ℕ) := floorScore * H N - H N / (312500 * (k N : ℝ))

theorem raw_floor : ∀ᶠ N : ℕ in evenInfinity, floorScore * H N < rawNet N := by
  filter_upwards [signed_price,eventually_even_ge 2] with N u n
  have h : floorScore < (reflectedWaves N).net N (H N) := by
    convert lt_of_lt_of_le u.1 u.2 using 1
    norm_num [floorScore]
  rw [score_sum] at h
  exact (lt_div_iff₀ (H_pos (by omega : 1 < N))).mp h

theorem thin_pair_price (n : 1024 ≤ N) (g : 10 ≤ Real.log N)
    (u : centralMass N ≤ threshold N) :
    2 * both N ≤ H N / (312500 * (k N : ℝ)) := by
  have x : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have v := kp N
  have z := singularSeries_pos N
  have l : 0 < Real.log N := by linarith
  have a := (central_from_count (by omega : 1 < N) g).trans u
  rw [threshold,sigma_eq,div_le_div_iff₀ x (by positivity)] at a
  have s := mul_le_mul_of_nonneg_right mass_upper (mul_pos z x).le
  have e₁ : c*b ≤ (3:ℝ)/50 := by norm_num [c,b,gap]
  have e₂ := mul_le_mul_of_nonneg_left e₁
    (by positivity : 0 ≤ ((hits N).card:ℝ) * (k N:ℝ) * Real.log N ^ 2)
  unfold H scale
  rw [paired n,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith only [a,s,e₂,mul_pos z x]

theorem thin_switched (n : 1024 ≤ N) (g : 10 ≤ Real.log N)
    (a : floorScore * H N < rawNet N)
    (u : centralMass N ≤ threshold N) : signedLimit N < switched N := by
  unfold signedLimit
  linarith only [a,parity_raw n,thin_pair_price n g u]

theorem signed_reduction :
    ∀ᶠ N : ℕ in evenInfinity, switched N ≤ signedLimit N → threshold N < centralMass N := by
  have l : ∀ᶠ N : ℕ in evenInfinity, 10 ≤ Real.log (N:ℝ) :=
    (Sampling.log_nat_top.eventually (eventually_ge_atTop 10)).filter_mono inf_le_left
  filter_upwards [eventually_even_ge 1024,l,raw_floor] with N n g h
  intro v
  exact lt_of_not_ge fun w => (thin_switched n g h w).not_ge v

theorem original_of_signed
    (u : ∀ᶠ N : ℕ in atTop, Even N → LocalGRH N → switched N ≤ signedLimit N) :
    Original := by
  obtain ⟨d,h⟩ := eventually_atTop.mp u
  obtain ⟨n,j⟩ := eventually_even_iff.mp signed_reduction
  refine ⟨twin_converges,positive_mass,max d n,?_⟩
  intro N _ hn ev _ g m
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  exact False.elim ((j N y ev (h N x ev g)).not_ge m)

#print axioms raw_floor
#print axioms thin_pair_price
#print axioms thin_switched
#print axioms signed_reduction
#print axioms original_of_signed

end ZwsAudit
end
