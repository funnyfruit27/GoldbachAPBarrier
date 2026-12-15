import ZwsCheckTriple
import Conjectures.Goldbach.ZwsSpectral.PrimeLawFactorsGroup

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! A whole logarithmic interval of coprime prime moduli, not an isolated modulus. -/
open SpectralChen.Sampling

def takePrimes (N : ℕ) (t : ℝ) := primesTo N 1 ((N:ℝ)^t)
def band (N : ℕ) := takePrimes N rightEnd \ takePrimes N leftEnd

theorem chosen (z : p ∈ band N) :
    p.Prime ∧ p.Coprime N ∧ (N:ℝ)^leftEnd < p ∧ (p:ℝ) ≤ (N:ℝ)^rightEnd := by
  obtain ⟨u,v⟩ := mem_sdiff.mp z
  obtain ⟨b₁,h,w⟩ := (mem_primesTo (by positivity)).mp u
  have k : (N:ℝ)^leftEnd < p := by
    by_contra! f
    exact v ((mem_primesTo (by positivity)).mpr ⟨f,h,w⟩)
  exact ⟨h,by simpa using w,k,b₁⟩

theorem band_sum (hn : 1 < N) :
    (∑ p ∈ band N, bias p) = accum N 1 ((N:ℝ)^rightEnd) - accum N 1 ((N:ℝ)^leftEnd) := by
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast (le_of_lt hn)
  have z : takePrimes N leftEnd ⊆ takePrimes N rightEnd :=
    primesTo_mono N 1 (Real.rpow_le_rpow_of_exponent_le h (by norm_num [leftEnd,rightEnd]))
  unfold band
  exact sum_sdiff_eq_sub z

theorem band_limit :
    Tendsto (fun N : ℕ => (∑ p ∈ band N, bias p) / Real.log N) atTop (𝓝 (2/25:ℝ)) := by
  have a₁ := initial.cdf leftEnd (by norm_num [leftEnd])
  have a₂ := initial.cdf rightEnd (by norm_num [rightEnd])
  have z := a₂.sub a₁
  rw [show (1:ℝ) * rightEnd - 1 * leftEnd = 2/25 by norm_num [leftEnd,rightEnd]] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 1] with N h
  simp only [band_sum h,sub_div,height,Nat.cast_one,div_one]

theorem length_band (hn : 1 < N) (z : p ∈ band N) :
    leftEnd < len N p ∧ len N p ≤ rightEnd := by
  obtain ⟨h,_,lo,hi⟩ := chosen z
  have hp : 0 < (p:ℝ) := by exact_mod_cast h.pos
  have n : 1 < (N:ℝ) := by exact_mod_cast hn
  have nl := Real.log_pos n
  have lo' := Real.log_lt_log (by positivity) lo
  have hi' := Real.log_le_log hp hi
  rw [Real.log_rpow (by positivity)] at lo' hi'
  exact ⟨(lt_div_iff₀ nl).mpr lo',(div_le_iff₀ nl).mpr hi'⟩

theorem band_coeff (hn : 1 < N) (z : p ∈ band N) :
    weight N p = len N p - b ∧ weight N p < -1/10 := by
  obtain ⟨m₁,m₂⟩ := length_band hn z
  have x := coeff_prime (chosen z).1
    ((by norm_num [a,leftEnd] : a ≤ leftEnd).trans m₁.le)
    (m₂.trans (by norm_num [b,gap,rightEnd]))
  refine ⟨x,?_⟩
  rw [x]
  norm_num [b,gap,rightEnd] at m₂ ⊢
  linarith

#print axioms chosen
#print axioms band_limit
#print axioms band_coeff

end ZwsAudit
end
