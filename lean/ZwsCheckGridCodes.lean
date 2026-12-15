import ZwsCheckGridPack
import ZwsCheckGridBins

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


def alph (n : ℕ) (D₀ : ℝ) := ⌈D₀ * Real.log n⌉₊ + 1

theorem key_range (hd : 0 < D₀) (hf : f ∈ boxes n k) :
    key D₀ f ∈ Fintype.piFinset (fun _ : Fin k => range (alph n D₀)) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨_,ha,hb⟩ := in_tuples.mp hf i
  rw [mem_range,alph,Nat.lt_succ_iff]
  exact Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hb.pos) (Nat.cast_le.mpr ha)) hd.le)

theorem code_count (hd : 0 < D₀) (A : Finset (Fin k → ℕ)) (hA : A ⊆ boxes n k) :
    (A.image (key D₀)).card ≤ (alph n D₀)^k := by
  have sub : A.image (key D₀) ⊆ Fintype.piFinset (fun _ : Fin k => range (alph n D₀)) := by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact key_range hd (hA hf)
  simpa only [Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
    using card_le_card sub

theorem alph_bound (hd : 0 < D₀) (n : ℕ) :
    (alph n D₀:ℝ) ≤ D₀*Real.log n+2 := by
  rw [alph,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (mul_nonneg hd.le (Real.log_natCast_nonneg n))]

def spaced (n j : ℕ) (D₀ : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactorsList, (D₀*Real.log n+2)^(4*j) ≤ (p:ℝ)

theorem enough (hd : 0 < D₀) (hj : 1 ≤ j) (hf : allPrime f) (hv : Box.val f ≤ n)
    (hm : spaced n j D₀ (Box.val f)) :
    ((alph n D₀:ℝ)^k) ≤ (n:ℝ)^(1/(4*(j:ℝ))) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hs : ((alph n D₀:ℝ)^k)^(4*j:ℕ) ≤ n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← Fintype.card_fin k,← card_univ,← prod_const]
    refine le_trans (b:=(Box.val f:ℝ)) ?_ (Nat.cast_le.mpr hv)
    rw [Box.val,Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
      (pow_le_pow_left₀ (by positivity) (alph_bound hd n) _).trans
        (hm _ ((permutes hf).mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have he := Real.rpow_le_rpow (by positivity) hs (by positivity : 0 ≤ 1/(4*(j:ℝ)))
  rwa [← Real.rpow_natCast_mul (by positivity),Nat.cast_mul,Nat.cast_ofNat,
    mul_one_div_cancel (by positivity),Real.rpow_one] at he

#print axioms code_count
#print axioms enough

end ZwsAudit.Grid
end
