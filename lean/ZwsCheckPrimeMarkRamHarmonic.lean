import ZwsCheckPrimeMarkRamInvert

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

local notation "τ" => Rougher.tau

def ramLoss (n s q : ℕ) := τ q^s * (q.gcd n:ℝ) / (q:ℝ)^2

lemma ram_loss_nn (n s q : ℕ) : 0 ≤ ramLoss n s q := by
  have := tau_nn q
  unfold ramLoss
  positivity

lemma harmonic_lift (hq : 0 < q) (hd : 0 < d) (hn : q = d*r) (h : q.gcd n = d) (s : ℕ) :
    ramLoss n s q ≤ τ d ^ s / d * (τ r ^ s / r) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun hz => by simp [hz] at hn;omega
  rw [ramLoss,h,hn,Nat.cast_mul,div_mul_div_comm,← mul_pow]
  have hv : 0 < (d:ℝ) * r := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (tau_nn _) (tau_mul d r) s) hv.le)
  rw [div_le_div_iff₀ (by positivity) hv]
  have he : (d:ℝ) ≤ d * (r:ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hr)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (pow_nonneg (tau_nn _) s))
    hv.le).trans_eq (by ring)

lemma harmonic_price (hn : 1 ≤ n) (s : ℕ) :
    ∑ q ∈ Icc 1 n, ramLoss n s q ≤ envelope n ^ (2^s + 2^s) := by
  let f := fun q : ℕ => (q.gcd n,q/(q.gcd n))
  let v := fun z : ℕ × ℕ => τ z.1^s/z.1 * (τ z.2^s/z.2)
  have h0 (z : ℕ × ℕ) : 0 ≤ v z := by
    have := tau_nn z.1
    have := tau_nn z.2
    unfold v
    positivity
  have h1 (q) (hq : q ∈ Icc 1 n) : 1 ≤ q.gcd n ∧ q.gcd n * (q / q.gcd n) = q :=
    ⟨Nat.gcd_pos_of_pos_left n (mem_Icc.mp hq).1,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)⟩
  have hi : Set.InjOn f (Icc 1 n) := fun p hp q hq h =>
    (h1 p hp).2.symm.trans ((congrArg (fun x : ℕ × ℕ => x.1*x.2) h).trans (h1 q hq).2)
  have hs : (Icc 1 n).image f ⊆ Icc 1 n ×ˢ Icc 1 n := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_Icc.mp hq
    have hx := Nat.le_of_dvd ha (Nat.gcd_dvd_left q n)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(h1 q hq).1,hx.trans hb⟩,
      mem_Icc.mpr ⟨Nat.div_pos hx (h1 q hq).1,(Nat.div_le_self ..).trans hb⟩⟩
  calc
    _ ≤ ∑ z ∈ (Icc 1 n).image f, v z := by
      rw [sum_image hi]
      exact sum_le_sum fun q hq => harmonic_lift (mem_Icc.mp hq).1
        (h1 q hq).1 (h1 q hq).2.symm rfl s
    _ ≤ ∑ z ∈ Icc 1 n ×ˢ Icc 1 n, v z :=
      sum_le_sum_of_subset_of_nonneg hs fun z _ _ => h0 z
    _ = divisorMoment n s * divisorMoment n s := by
      rw [sum_product,divisorMoment,sum_mul]
      simp only [v,mul_sum]
    _ ≤ _ := by
      have hi := divisor_moment_harmonic hn s
      have hv : 0 ≤ divisorMoment n s :=
        sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nn _) _) (by positivity)
      rw [pow_add]
      exact mul_le_mul hi hi hv (hv.trans hi)

#print axioms ram_loss_nn
#print axioms harmonic_lift
#print axioms harmonic_price

end ZwsAudit.PrimeMark
end
