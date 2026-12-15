import ZwsCheckTest
import Conjectures.Goldbach.ZwsSpectral

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Use the published signed inequality itself. No extra spectral or GRH axiom. -/

theorem published_floor :
    ∀ᶠ N : ℕ in evenInfinity, floorScore * H N < total N := by
  filter_upwards [signed_price,eventually_even_ge 2] with N u n
  have h : floorScore < (reflectedWaves N).net N (H N) := by
    convert lt_of_lt_of_le u.1 u.2 using 1
    norm_num [floorScore]
  exact (lt_div_iff₀ (H_pos (by omega : 1 < N))).mp (h.trans_le (net_to_total N))

theorem zws_transfer :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      floorScore * H N < total N ∧
      (share N → threshold N < centralMass N) ∧
      (centralMass N ≤ threshold N → both N < total N / (1000 * (k N:ℝ))) := by
  apply eventually_even_iff.mp
  have t : ∀ᶠ N : ℕ in evenInfinity, 10 ≤ Real.log (N:ℝ) :=
    (Sampling.log_nat_top.eventually (eventually_ge_atTop 10)).filter_mono inf_le_left
  filter_upwards [published_floor,eventually_even_ge 1024,t] with N h n z
  exact ⟨h,from_share n z h,scarce_overlap n z h⟩

#print axioms signed_price
#print axioms published_floor
#print axioms zws_transfer
#print axioms Conjectures.Goldbach.ZwsSpectral

end ZwsAudit
end
