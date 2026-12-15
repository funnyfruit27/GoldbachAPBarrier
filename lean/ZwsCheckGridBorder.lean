import ZwsCheckGridCounting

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

def narrow (n : ℕ) (X₀ D₀ : ℝ) := (bandSet n X₀ (X₀/D₀)).biUnion (multiples n)

def stain (n : ℕ) (X₀ : ℝ) :=
  (Icc 1 n).filter (fun m => ¬Squarefree m ∧ ∀ p ∈ m.primeFactorsList, ⌊X₀/4⌋₊ < p)

theorem half (hd : 2 ≤ D₀) (hx : 0 ≤ X₀) :
    X₀/2 ≤ X₀-X₀/D₀ := by
  have hp : 0 < D₀ := by linarith
  have hl : X₀/D₀ ≤ X₀/2 :=
    div_le_div_of_nonneg_left hx (by norm_num) hd
  linarith

theorem narrow_bound (hd : 2 ≤ D₀) (hx : D₀ ≤ X₀) (n : ℕ) :
    ((narrow n X₀ D₀).card:ℝ) ≤ 6*((n:ℝ)/D₀) := by
  have hp : 0 < D₀ := by linarith
  have hu := hp.trans_le hx
  have hq : 1 ≤ X₀/D₀ := (one_le_div hp).mpr hx
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (show (narrow n X₀ D₀).card ≤
    ∑ p ∈ bandSet n X₀ (X₀/D₀), (multiples n p).card from card_biUnion_le)
  rw [Nat.cast_sum] at hh
  have hc (p : ℕ) (i : p ∈ bandSet n X₀ (X₀/D₀)) :
      ((multiples n p).card:ℝ) ≤ n / (X₀/2) := by
    have hl := (abs_le.mp (mem_filter.mp i).2).1
    exact (many_dvd n p).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) ((half hd hu.le).trans (by linarith)))
  refine hh.trans ((sum_le_sum hc).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hf := (band_card n (show 0 ≤ X₀/D₀ by positivity) X₀).trans
    (show 2*(X₀/D₀)+1 ≤ 3*(X₀/D₀) by linarith)
  exact (mul_le_mul_of_nonneg_right hf (show 0 ≤ (n:ℝ)/(X₀/2) by positivity)).trans_eq
    (by field_simp;ring)

theorem stain_bound (hd : 8 ≤ D₀) (hx : D₀ ≤ X₀) (hn : X₀ ≤ n) :
    ((stain n X₀).card:ℝ) ≤ 8*((n:ℝ)/D₀) := by
  let u := ⌊X₀/4⌋₊
  have hp : 0 < D₀ := by linarith
  have hh : 1 ≤ u := Nat.le_floor (by push_cast;linarith)
  have hn' : u ≤ n := Nat.floor_le_of_le (by linarith)
  have hz : 0 < (u:ℝ) := by exact_mod_cast hh
  have hw : D₀ ≤ 8*(u:ℝ) := by
    have he : X₀/4 < (u:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  refine (square_count hh hn' (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ hz hp]
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)).trans_eq (by ring)

#print axioms narrow_bound
#print axioms stain_bound

end ZwsAudit.Grid
end
