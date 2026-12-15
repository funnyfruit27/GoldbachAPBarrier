import ZwsCheckSieveAtoms
import ZwsCheckSieveBoxes

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def level (x : ℝ) (m : ℕ) : ℝ := Real.exp (x * (4*(m:ℝ)+6))
variable {P S : Finset ℕ} {b : ℕ → Fin h} {W : Finset (Finset ℕ)}

theorem prime_log (hp : Nat.Prime p) : 0 ≤ ltSum p :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem mod_log (hS : ∀ p ∈ S, Nat.Prime p) :
    Real.log (modulus S) = ∑ p ∈ S, ltSum p := by
  unfold modulus ltSum
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hS p hp).ne_zero

theorem top_sub (P : Finset ℕ) (b : ℕ → Fin h) (m : ℕ) :
    top P b m ⊆ bot P b m := by
  intro S hS
  exact mem_filter.mpr ⟨(mem_filter.mp hS).1, Or.inl (mem_filter.mp hS).2⟩

theorem level_spec (hh : 0 < h) (hx : 0 ≤ x) (hP : ∀ p ∈ P, Nat.Prime p)
    (hb : partitionOK P x b) (hS : S ∈ bot P b m) :
    (∀ p ∈ S, Nat.Prime p) ∧ 1 ≤ modulus S ∧ (modulus S:ℝ) ≤ level x m := by
  obtain ⟨hs,hD⟩ := mem_filter.mp hS
  have hsp (p) (hp : p ∈ S) := hP p (mem_powerset.mp hs hp)
  have hr := brackets (P:=P) (b:=b) (a:=fun _ => 0) (t':=ltSum) m hh hx
    (fun p hp => ⟨le_rfl, zero_le_one, prime_log (hP p hp), (hb p hp).1⟩)
  refine ⟨hsp, mod_pos hsp, (Real.log_le_iff_le_exp ?_).mp ?_⟩
  · exact_mod_cast mod_pos hsp
  · rw [mod_log hsp]
    exact hr.2.2.2.2.2 _ hs hD

theorem level_card (hh : 0 < h) (hx : 0 ≤ x) (hP : ∀ p ∈ P, Nat.Prime p)
    (hb : partitionOK P x b) (hW : W ⊆ bot P b m) :
    (W.card : ℝ) ≤ level x m := by
  have ht : W.card ≤ (Icc 1 ⌊level x m⌋₊).card := by
    refine card_le_card_of_injOn modulus (fun S hS => ?_) (fun S hS T hT eq => ?_)
    · obtain ⟨-,hu,hv⟩ := level_spec hh hx hP hb (hW hS)
      exact mem_Icc.mpr ⟨hu, Nat.le_floor hv⟩
    · exact mod_inj (level_spec hh hx hP hb (hW hS)).1 (level_spec hh hx hP hb (hW hT)).1 eq
  rw [Nat.card_Icc, Nat.add_sub_cancel] at ht
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (Real.exp_pos _).le)

#print axioms mod_log
#print axioms level_spec
#print axioms level_card

end ZwsAudit.Sieve
end
