import ZwsCheckPivotReflect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

lemma as_samples (f : ℕ → ℝ) (Q : ℕ) (hp : 0 < p) :
    poly f Q p = ∑ d ∈ p.divisors, if d ≤ Q then f d else 0 := by
  have hh : (Icc 1 Q).filter (· ∣ p) = p.divisors.filter (· ≤ Q) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hp.ne'⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,h.2⟩,h.1.1⟩⟩
  rw [poly,← sum_filter,hh,sum_filter]

lemma plain_value (Q : ℕ) (hp : 0 < p) (hz : beyond z p) :
    plain Q p = log p * poly (coefAt z false) Q p - poly (coefAt z true) Q p := by
  rw [as_samples _ _ hp,as_samples _ _ hp,plain,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hh : beyond z d := fun _ hr ha =>
    hz _ hr (ha.trans (Nat.mem_divisors.mp hd).1)
  rw [coef_on _ hh,coef_on _ hh]
  by_cases h : d ≤ Q <;> simp [h,gainAt]
  ring

lemma plain_major (Q : ℕ) (hb : Twins.both n z p) :
    plain Q p ^ 2 ≤ 2 * log n ^ 2 * poly (coefAt z false) Q p ^ 2 +
      2 * poly (coefAt z true) Q p ^ 2 := by
  rw [plain_value _ hb.1 hb.2.2.1]
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (log_nn _) (log_order hb.2.1.le) 2) (sq_nonneg (poly (coefAt z false) Q p))
  nlinarith only [he,sq_nonneg (log p * poly (coefAt z false) Q p + poly (coefAt z true) Q p)]

#print axioms as_samples
#print axioms plain_value
#print axioms plain_major

end ZwsAudit.Pivot
end
