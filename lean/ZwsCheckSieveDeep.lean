import ZwsCheckSieveDensity
import ZwsCheckSieveCeiling

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def highCut (n D : ℕ) := Real.log n ^ D
def highSet (n D : ℕ) := head (highCut n D)

theorem high_limit (hD : 1 ≤ D) : Tendsto (fun n : ℕ => highCut n D) atTop atTop := by
  have ht := (tendsto_rpow_atTop (by exact_mod_cast hD : (0:ℝ)<D)).comp logNatTop
  exact ht.congr (fun n => Real.rpow_natCast (Real.log n) D)

theorem high_log (n D : ℕ) :
    Real.log (highCut n D) = (D:ℝ) * Real.log (Real.log n) := Real.log_pow _ _

theorem high_density : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 1 ≤ D ∧
    ∀ᶠ n : ℕ in atTop, Even n → ∀ P ⊆ head (Real.log n),
      density (localMass n) (highSet n D) ≤ ε * density (localMass n) P := by
  intro ε hε
  obtain ⟨c,hc,h⟩ := density_uniform
  let z := Real.exp (-Real.eulerMascheroniConstant)
  have hz : 0 < z := Real.exp_pos _
  obtain ⟨D,hD⟩ := exists_nat_gt (4*z/(ε*c))
  have hp : 1 ≤ D := by
    exact_mod_cast (show (0:ℝ) < D from lt_trans (by positivity) hD)
  have ht := (mertens_third_theorem_tendsto.comp (high_limit hp)).eventually
    (gt_mem_nhds (show z < 2*z by linarith))
  refine ⟨D,hp,?_⟩
  filter_upwards [h,ht,eventually_gt_atTop 0,
    logNatTop.eventually (eventually_gt_atTop 1)] with n hn hm h0 hl
  intro he P hP
  change Real.log (highCut n D) * base (highSet n D) < 2*z at hm
  rw [high_log] at hm
  have hW (p : ℕ) (h' : p ∈ highSet n D) := (Nat.mem_primesLE.mp h').2
  have hu := density_ceiling h0 he hW
  have hd := hn he P hP
  have hdp : (0:ℝ) < D := by exact_mod_cast hp
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos n
  have hh := (div_lt_iff₀ (mul_pos hε hc)).mp hD
  have hpos := mul_pos hdp (Real.log_pos hl)
  refine hu.trans ?_
  apply le_of_mul_le_mul_left _ hpos
  linarith only [mul_lt_mul_of_pos_right hm hs, mul_lt_mul_of_pos_right hh hs,
    mul_le_mul_of_nonneg_left hd (mul_pos hdp hε).le]

#print axioms high_limit
#print axioms high_density

end ZwsAudit.Sieve
end
