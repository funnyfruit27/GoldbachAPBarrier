import ZwsCheckPrimeMarkLawDensity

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

lemma chance_flag (L : ℝ) (x : ZMod M) :
    markChance L x = unitFlag x / (L * unitFraction M) := by
  unfold markChance unitFlag
  split <;> simp [one_div]

lemma scaled_chance (hl : 0 < L) (ht : 0 < T) (C : ℝ) (x y : ZMod M) :
    C * (markChance L x * markChance T y) * (L*T) =
      (C / unitFraction M ^ 2) * (unitFlag x * unitFlag y) := by
  have h0 := fraction_pos (NeZero.pos M)
  rw [chance_flag,chance_flag]
  field_simp

theorem joint_exact (n M : ℕ) [NeZero M] (L T C : ℝ)
    (hl : 2 ≤ L*unitFraction M) (ht : 2 ≤ T*unitFraction M) (hc : 0 ≤ C) (hk : C ≤ 2) :
    (pairLaw n M L T C hl ht hc hk).jointMass = C * pairFactor n M := by
  have h0 := fraction_pos (NeZero.pos M)
  have h1 : 0 < L := pos_of_mul_pos_left (by linarith : 0 < L*unitFraction M) h0.le
  have h2 : 0 < T := pos_of_mul_pos_left (by linarith : 0 < T*unitFraction M) h0.le
  rw [MarkLaw.joint_expand]
  simp only [pairLaw_both,scaled_chance h1 h2,← mul_sum]
  rw [mul_div_assoc,joint_flags,pairFactor]
  field_simp

theorem joint_variable (n M : ℕ) [NeZero M] (hl : 2 ≤ L*unitFraction M)
    (ht : 2 ≤ T*unitFraction M) (hc : C ∈ Set.Icc (0:ℝ) 2) :
    ∃ w : MarkLaw n M L T, w.jointMass = C * pairFactor n M ∧ (C = 0 → w.avoids) := by
  refine ⟨pairLaw n M L T C hl ht hc.1 hc.2,joint_exact ..,?_⟩
  intro hz x
  rw [pairLaw_both,hz,zero_mul]

theorem unit_witness (ev : Even n) (M : ℕ) [NeZero M] :
    ∃ x : ZMod M, IsUnit x ∧ IsUnit ((n:ZMod M)-x) := by
  by_contra! hh
  have hx (u : (ZMod M)ˣ) : unitFlag ((n:ZMod M)-(u:ZMod M)) = 0 :=
    ite_eq_right (hh u u.isUnit)
  have hy := unit_overlap n M
  simp only [hx,sum_const_zero,zero_div] at hy
  exact (Sieve.density_pos ev (fun _ h => Nat.prime_of_mem_primeFactors h)
    (P:=M.primeFactors)).ne' hy.symm

#print axioms chance_flag
#print axioms scaled_chance
#print axioms joint_exact
#print axioms joint_variable
#print axioms unit_witness

end ZwsAudit.PrimeMark
end
