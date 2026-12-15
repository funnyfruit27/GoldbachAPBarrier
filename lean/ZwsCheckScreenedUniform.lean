import ZwsCheckScreenedAbsolute
import ZwsCheckHingeAP

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open AquilaHinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/- Specialization of ZwsCheckHingeAquila.estimateFromBase to a variable exponent
   down to zero. The zero-exponent correction uses the singular series. -/
theorem base_control (hg : Global) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 1/4 →
      ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β) := by
  have hm := mertens_small hg
  obtain ⟨K,hK,h⟩ := baseFromMertens (mertens_bound hg)
    (GoldbachGrahamMoebius.hc_moebius_aux_axer hm)
    (GoldbachMoebiusLog.tendsto_logMoebiusSum_one hm) (1/4) (by norm_num) (by norm_num)
  exact ⟨K,hK,fun β _ hβ y hy => (h y hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg hβ)) (zero_le_one.trans hK))⟩

theorem mean_error {K β z : ℝ} {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) (hz : 0 ≤ z)
    (hK : 1 ≤ K) (hβ : 0 ≤ β) (hbase : ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β))
    (hm : Summable (weightedCorrection N β)) :
    |average N z - sigma N| ≤ K * ((N:ℝ)^z)^(-β) * ∑' n, weightedCorrection N β n := by
  obtain ⟨_,_,hAbs⟩ := mass_abs
  have hN' : 1 ≤ N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN'
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hN1
  let X := (N:ℝ)^z
  have hX : 1 ≤ X := Real.one_le_rpow hN1 hz
  have hlog : Real.log X = z * Real.log N := by
    rw [Real.log_rpow hN0, mul_comm]
  have hgAbs : Summable (fun n : ℕ => |correctionSequence N n|) := by
    have hh : Summable (fun n : ℕ => weightedCorrection N 0 n) := (hAbs N hN hEven).1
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
  change |(∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d.Coprime N),
    (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) * (z * Real.log N - Real.log d)) -
    sigma N| ≤ _
  rw [hsum, ← aquila_constant, ← correctionMass N hN' hEven hgAbs]
  exact AquilaHinge.transfer X β K hX hβ hK (correctionSequence N) baseHinge
    ArithmeticFunction.map_zero hg hm hbase

theorem envelope (hg : Global) : ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, 2 ≤ n → Even n →
    ∀ z : ℝ, 0 ≤ z → |average n z| ≤ A*sigma n := by
  obtain ⟨K,hK,h⟩ := base_control hg
  obtain ⟨C,hC,hW⟩ := mass_abs
  have h0 := zero_le_one.trans hK
  refine ⟨K*C+1,by linarith [mul_nonneg h0 hC.le],fun n hn ev z hz => ?_⟩
  have he := mean_error hn ev hz hK (le_refl (0:ℝ)) (h 0 le_rfl (by norm_num)) (hW n hn ev).1
  rw [neg_zero,rpow_zero,mul_one] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (hW n hn ev).2 h0)
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  rw [abs_le]
  constructor <;> linarith only [h1,h2,sigma_ge hn ev]

theorem away (hg : Global) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ z : ℝ, δ ≤ z →
    |average n z - sigma n| ≤ ε * sigma n := by
  obtain ⟨K,hK,h⟩ := base_control hg
  obtain ⟨D,hD,hW⟩ := weightedCorrectionBound (1/4) (δ/8) (by norm_num) (by positivity)
  have h0 := zero_lt_one.trans_le hK
  filter_upwards [eventually_ge_atTop 2,Hinge.slow (K*D/ε) 0
    (show 0 < δ/8 by positivity)] with n hn hs ev z hz
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 := zero_lt_one.trans_le hn'
  have h1 := mean_error hn ev (hδ.le.trans hz) hK (by norm_num : (0:ℝ) ≤ 1/4)
    (h _ (by norm_num) le_rfl) (hW n (by omega)).1
  refine (h1.trans (mul_le_mul_of_nonneg_left (hW n (by omega)).2 (by positivity))).trans ?_
  rw [← Real.rpow_mul hn0.le]
  have h2 := Real.rpow_le_rpow_of_exponent_le hn' (show z*(-(1/4:ℝ)) ≤ -(δ/8)-δ/8 by linarith)
  rw [pow_zero,mul_one,div_le_iff₀ he] at hs
  rw [show -(δ/8:ℝ)-δ/8 = -(δ/8) + -(δ/8) by ring,Real.rpow_add hn0,
    Real.rpow_neg hn0.le] at h2
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h0.le)
    (show 0 ≤ D*(n:ℝ)^(δ/8) by positivity))
  refine hh.trans (le_trans ?_ (le_mul_of_one_le_right he.le (sigma_ge hn ev)))
  have h3 := (div_le_iff₀ (show 0 < (n:ℝ)^(δ/8) by positivity)).mpr
    (by linarith only [hs] : K*D ≤ ε*(n:ℝ)^(δ/8))
  exact le_trans (le_of_eq (by field_simp : _ = K*D/((n:ℝ)^(δ/8)))) h3

#print axioms base_control
#print axioms mean_error
#print axioms envelope
#print axioms away

end ZwsAudit.Screened
end
