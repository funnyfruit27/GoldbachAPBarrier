import ZwsCheckBoxUniform

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {D₀ : ℝ}

def slot (D₀ : ℝ) (p : ℕ) := ⌈D₀ * Real.log p⌉₊
def edge (D₀ : ℝ) (i : ℕ) := ⌊Real.exp (i / D₀)⌋₊

theorem slot_pos (hd : 0 < D₀) (hp : 2 ≤ p) : 0 < slot D₀ p :=
  Nat.ceil_pos.mpr (mul_pos hd (Real.log_pos (by exact_mod_cast (show 1<p by omega))))

theorem before (hd : 0 < D₀) (hp : 1 ≤ p) :
    p ≤ edge D₀ i ↔ slot D₀ p ≤ i := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  rw [edge,slot,Nat.le_floor_iff (by positivity),Nat.ceil_le,
    ← Real.log_le_iff_le_exp hp',le_div_iff₀ hd,mul_comm]

theorem at_slot (hd : 0 < D₀) (hp : 2 ≤ p) :
    (edge D₀ (i-1) < p ∧ p ≤ edge D₀ i) ↔ slot D₀ p = i := by
  have hn : 1 ≤ p := by omega
  have hh := slot_pos hd hp
  rw [← not_le,before hd hn,before hd hn]
  omega

theorem slot_close (hd : 0 < D₀) (he : slot D₀ p = slot D₀ q) :
    Real.log p < Real.log q + 1/D₀ := by
  have h1 : D₀ * Real.log p ≤ slot D₀ p := Nat.le_ceil _
  have h2 : (slot D₀ q:ℝ) < D₀ * Real.log q + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hd.le (Real.log_natCast_nonneg _))
  rw [he] at h1
  rw [← mul_lt_mul_iff_right₀ hd,mul_add,mul_one_div_cancel hd.ne']
  exact h1.trans_lt h2

theorem edge_pos (hd : 0 < D₀) (i : ℕ) : 1 ≤ edge D₀ i := by
  rw [edge,Nat.le_floor_iff (by positivity),Nat.cast_one]
  exact Real.one_le_exp (by positivity)

theorem edge_le (hd : 0 < D₀) (hp : 2 ≤ p) :
    (edge D₀ (slot D₀ p) : ℝ) ≤ Real.exp (1/D₀) * p := by
  have hv : (0:ℝ)<p := by exact_mod_cast (by omega : 0 < p)
  have hm := Nat.ceil_lt_add_one (mul_nonneg hd.le (Real.log_natCast_nonneg p))
  refine (Nat.floor_le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log hv,← Real.exp_add,Real.exp_le_exp]
  change ((⌈D₀ * Real.log p⌉₊:ℕ):ℝ)/D₀ ≤ _
  rw [div_le_iff₀ hd,add_mul,one_div_mul_cancel hd.ne']
  linarith

#print axioms at_slot
#print axioms edge_le

end ZwsAudit.Grid
end
