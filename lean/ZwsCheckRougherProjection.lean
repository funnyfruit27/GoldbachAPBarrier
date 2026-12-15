import ZwsCheckRougherLocal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma fourier_eq (n : ℕ) (hq : 1 ≤ q) :
    normal q * ram n q = localFourier n q := by
  rw [← ram_eq n hq,Tune.raw,localFourier,mul_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases hx : d ∣ n
  · simp only [Tune.hits,ite_eq_left hx]
    exact (mul_assoc _ _ _).symm.trans (weight_eq hd).symm
  simp [Tune.hits,hx]

lemma single_response (n : ℕ) (he : 1 ≤ e) (hq : 1 ≤ q) :
    e * (∑ d ∈ q.divisors, weight q d * rate n e d) =
      if q ∣ e then localFourier n q else 0 := by
  calc
    _ = normal q * Tune.raw q (fun d => Tune.hits n (e.gcd d)) := by
      simp only [Tune.raw,mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [weight_eq hd,← diagonal_rate he (Nat.pos_of_mem_divisors hd)]
      ring
    _ = _ := by
      rw [invert.mp (gate_sum n he) q hq,mul_ite,mul_zero,fourier_eq n hq]

theorem projection (n : ℕ) (he : 1 ≤ e) (hx : e ≤ X) :
    block X (fun d => rate n e d) = localMass n e := by
  apply mul_left_cancel₀ (by positivity : (e:ℝ) ≠ 0)
  rw [block,mul_sum,← synthesize n e]
  have h : (Icc 1 X).filter (fun q => q ∣ e) = e.divisors := by
    ext q
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 he,
      (Nat.le_of_dvd he h.1).trans hx⟩,h.1⟩⟩
  refine Eq.trans (sum_congr rfl fun q hq => single_response n he (mem_Icc.mp hq).1) ?_
  rw [← sum_filter,h]

#print axioms fourier_eq
#print axioms single_response
#print axioms projection

end ZwsAudit.Rougher
end
