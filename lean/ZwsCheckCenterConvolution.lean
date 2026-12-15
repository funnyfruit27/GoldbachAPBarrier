import ZwsCheckCenterMass

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
/- Adapted from the corresponding arithmetic estimates in ZwsCheckHingeAquila.
   Based on AlpogeAquilaHingeMobiusTotientPowerSaving, Apache-2.0.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/49ca6da4d784375fd8d1b5425b01e4de4047b2f2/lean/Conjectures/Goldbach/AlpogeAquilaHingeMobiusTotientPowerSaving.lean
   The new bound at exponent zero keeps the full singular series. -/
open AquilaHinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem generic (N : ℕ) (z : ℝ) (hN : 2 ≤ N) (hEven : Even N) (hz₀ : 0 ≤ z)
    (hβ : 0 ≤ β) (hK : 1 ≤ C)
    (hbase : ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ C*y^(-β))
    (hm : Summable (weightedCorrection N β)) :
    |Hinge.average N z - sigma N| ≤
       C * ((N:ℝ)^z)^(-β) * (∑' n : ℕ, weightedCorrection N β n) := by
  have hN' : 1 ≤ N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN'
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hN1
  let X := (N:ℝ)^z
  have hX : 1 ≤ X := Real.one_le_rpow hN1 hz₀
  have hlog : Real.log X = z * Real.log N := by
    rw [Real.log_rpow hN0, mul_comm]
  have hgAbs : Summable (fun n : ℕ => |correctionSequence N n|) := by
    have hh : Summable (fun n : ℕ => weightedCorrection N 0 n) := (correction_bound.choose_spec.2 N hN hEven).1
    simpa only [weightedCorrection, Real.rpow_zero, mul_one] using hh
  have hg := (show Summable (fun n : ℕ => ‖correctionSequence N n‖) by
    simpa only [Real.norm_eq_abs] using hgAbs).of_norm
  have hConv : ∀ d : ℕ, sievedCoefficient N d =
      ∑ p ∈ d.divisorsAntidiagonal, correctionSequence N p.1 * mobiusKernel p.2 := by
    intro d
    rw [← correctionConvolution, mul_comm, ArithmeticFunction.mul_apply]
  have hsum :
      (∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) * (z * Real.log N - Real.log d)) =
      ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, correctionSequence N j * baseHinge (X/(j:ℝ)) := by
    rw [← hlog, Finset.sum_filter]
    have he :
        (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, if d.Coprime N then
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
          (Real.log X - Real.log d) else 0) =
        ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, sievedCoefficient N d * (Real.log X - Real.log d) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.Coprime N <;> simp [sievedCoefficient, hd]
    rw [he]
    simp_rw [hConv]
    exact hingeConvolution (correctionSequence N) mobiusKernel X hX
  unfold Hinge.average mob
  rw [hsum,← Hinge.aquila_constant,← correctionMass N hN' hEven hgAbs]
  exact transfer X β C hX hβ hK (correctionSequence N) baseHinge
    ArithmeticFunction.map_zero hg hm hbase

#print axioms generic

end ZwsAudit.Center
end
