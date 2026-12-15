import ZwsCheckGridAlign

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}


variable {X₀ : ℝ}

theorem step_size (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp x ≤ 1+2*x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

def spread (n : ℕ) (D₀ : ℝ) := 4*Real.log n*((n:ℝ)/D₀)

theorem right_dist (hl : 4 ≤ Real.log n) (hd : 2*Real.log n^2 ≤ D₀)
    (hm : m ∈ Icc 1 n) (hr : r ∈ Icc 1 n) (he : (hist D₀ m).Perm (hist D₀ r)) :
    (r:ℝ) - m ≤ spread n D₀ := by
  have hp : 0 < D₀ := by nlinarith
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
  have hh := rank_bound hm1 hm2
  have hk : (rank m:ℝ)/D₀ ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h1 := (product_le hp hm1 (mem_Icc.mp hr).1 he).trans
    (mul_le_mul_of_nonneg_right (step_size (by positivity) hk) (Nat.cast_nonneg _))
  refine (sub_le_sub h1 (le_refl (m:ℝ)) : (r:ℝ)-m ≤ (1+2*((rank m:ℝ)/D₀))*m-m).trans ?_
  rw [spread]
  have h2 := mul_le_mul hh (Nat.cast_le.mpr hm2 : (m:ℝ) ≤ n) (Nat.cast_nonneg _)
    (by linarith)
  field_simp
  nlinarith only [h2]

theorem near_val (hl : 4 ≤ Real.log n) (hd : 2*Real.log n^2 ≤ D₀)
    (hm : m ∈ Icc 1 n) (hr : r ∈ Icc 1 n) (he : (hist D₀ m).Perm (hist D₀ r)) :
    |(r:ℝ)-m| ≤ spread n D₀ :=
  abs_le.mpr ⟨by linarith only [right_dist hl hd hr hm he.symm], right_dist hl hd hm hr he⟩

theorem near_floor (hd : 0 < D₀) (hx : 0 ≤ X₀) (hs : ∀ p ∈ m.primeFactorsList, X₀ ≤ p)
    (he : (hist D₀ m).Perm (hist D₀ r)) :
    ∀ q ∈ r.primeFactorsList, X₀-X₀/D₀ ≤ (q:ℝ) := by
  intro q hq
  have hn : slot D₀ q ∈ hist D₀ m := he.mem_iff.mpr (List.mem_map_of_mem hq)
  obtain ⟨p,hp,h⟩ := List.mem_map.mp hn
  have hv : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).pos
  have hu : 0 < (q:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hq).pos
  have h1 := slot_close hd h
  have h2 := Real.exp_le_exp.mpr (by linarith only [h1] :
    -(1/D₀)+Real.log p ≤ Real.log q)
  rw [Real.exp_add,Real.exp_log hu,Real.exp_log hv] at h2
  have hg := mul_le_mul_of_nonneg_left (hs p hp) (Real.exp_pos (-(1/D₀))).le
  have hb := (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (1/D₀))
    hx).trans (hg.trans h2)
  simpa only [sub_mul,one_mul,div_mul_eq_mul_div] using hb

#print axioms near_val
#print axioms near_floor

end ZwsAudit.Grid
end
