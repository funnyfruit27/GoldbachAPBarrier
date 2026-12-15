import ZwsCheckPrimeMarkGuardMode

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable [NeZero M]

lemma mode_diag (ev : Even n) (hU : U ⊆ M.primeFactors) :
    (∑ u : (ZMod M)ˣ, guardMode n U (twinVal n u) * guardMode n U (twinVal n u)) /
      (M.totient:ℝ) = guardOdds (localMass n) U := by
  simp only [product_bit,union_idempotent]
  rw [guard_product n hU (pairBit n U U)]
  refine prod_congr rfl fun p hp => ?_
  have h := (Sieve.mass_bounds ev (Nat.prime_of_mem_primeFactors (hU hp))).2.1
  simpa only [pairBit,ite_eq_left hp] using
    guardBit_variance (show localMass n p < 1 by linarith)

lemma mode_off (ev : Even n) (hU : U ⊆ M.primeFactors) (hV : V ⊆ M.primeFactors)
    (hne : U ≠ V) :
    (∑ u : (ZMod M)ˣ, guardMode n U (twinVal n u) * guardMode n V (twinVal n u)) /
      (M.totient:ℝ) = 0 := by
  simp only [product_bit]
  rw [guard_product n (union_subset hU hV) (pairBit n U V)]
  obtain ⟨p,hp⟩ := not_forall.mp (mt Finset.ext hne)
  have hu : p ∈ U ∪ V := mem_union.mpr (by tauto)
  refine prod_eq_zero hu ?_
  have h := (Sieve.mass_bounds ev (Nat.prime_of_mem_primeFactors (union_subset hU hV hu))).2.1
  have hv := guardBit_zeroMean (show localMass n p < 1 by linarith)
  rcases mem_union.mp hu with h1|h1
  · simpa only [pairBit,ite_eq_left h1,ite_eq_right (show p ∉ V by tauto),mul_one] using hv
  simpa only [pairBit,ite_eq_left h1,ite_eq_right (show p ∉ U by tauto),one_mul] using hv

lemma mode_ortho (ev : Even n) (hU : U ⊆ M.primeFactors) (hV : V ⊆ M.primeFactors) :
    (∑ u : (ZMod M)ˣ, guardMode n U (twinVal n u) * guardMode n V (twinVal n u)) =
      if U = V then (M.totient:ℝ)*guardOdds (localMass n) U else 0 := by
  have hp : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  split
  next h =>
    subst V
    rw [mul_comm]
    exact (div_eq_iff hp.ne').mp (mode_diag ev hU)
  next h =>
    simpa using (div_eq_iff hp.ne').mp (mode_off ev hU hV h)

#print axioms mode_diag
#print axioms mode_off
#print axioms mode_ortho

end ZwsAudit.PrimeMark
end
