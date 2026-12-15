import ZwsCheckGridCells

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


def High (n j m : ℕ) : Prop :=
  0 < m ∧ 2*m < n ∧ Squarefree m ∧ ∀ p ∈ m.primeFactorsList, 4*Real.log n^(3*j) ≤ p

structure Range (n j : ℕ) (D₀ ε : ℝ) : Prop where
  jpos : 1 ≤ j
  large : 4 ≤ Real.log n
  fine : 2*Real.log n^2 ≤ D₀
  pos : 0 < ε
  room : 2/Real.log (1+ε) ≤ Real.log n

theorem Range.ge (hh : Range n j D₀ ε) : 2 ≤ D₀ := by nlinarith [hh.fine,hh.large]
theorem Range.dp (hh : Range n j D₀ ε) : 0 < D₀ := by linarith [hh.ge]
theorem Range.thick (hh : Range n j D₀ ε) : 4 ≤ Real.log n^(3*j) :=
  hh.large.trans (le_self_pow₀ (by linarith [hh.large]) (by have := hh.jpos;omega))

theorem fits_cell (hh : Range n j D₀ ε) (hf : allPrime f) (hm : High n j (Box.val f)) :
    Fits n (lo D₀ (key D₀ f)) (hi D₀ (key D₀ f)) ∧ Tall n j (lo D₀ (key D₀ f)) := by
  have hv : Box.val f ≤ n := by have := hm.2.1;omega
  have hk : (k:ℝ)/D₀ ≤ 1/2 := by
    rw [div_le_iff₀ hh.dp]
    nlinarith only [hh.large,hh.fine,length_bound hf hv]
  have hu : Box.val (hi D₀ (key D₀ f)) ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine (growth hh.dp hf).trans ((mul_le_mul_of_nonneg_right (exp_small hk)
      (Nat.cast_nonneg _)).trans ?_)
    exact_mod_cast hm.2.1.le
  have hl : Tall n j (lo D₀ (key D₀ f)) := by
    intro i
    have hm' := hm.2.2.2 (f i) ((permutes hf).mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))
    exact guard hh.ge (hf i).two_le (by linarith [hh.thick]) hm'
  refine ⟨⟨fun i => ?_,fun i => ?_,fun i => ?_,hu⟩,hl⟩
  · exact_mod_cast (show (2:ℝ) ≤ lo D₀ (key D₀ f) i by linarith [hl i,hh.thick])
  · have hs := (at_slot hh.dp (hf i).two_le).mpr rfl
    exact hs.1.le.trans hs.2
  have hp : 0 < Box.val (hi D₀ (key D₀ f)) :=
    prod_pos fun _ _ => edge_pos hh.dp _
  exact (Nat.le_of_dvd hp (dvd_prod_of_mem _ (mem_univ i))).trans hu

#print axioms fits_cell

end ZwsAudit.Grid
end
