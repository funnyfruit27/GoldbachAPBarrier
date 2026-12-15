import ZwsCheckMarkedForced

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma coeff_sub (e s : ℕ) : Zero.coeff (e*s) ≤ Zero.coeff e * Zero.coeff s := by
  by_cases h : Squarefree (e*s)
  · exact le_of_eq (coeff_mul (Nat.coprime_of_squarefree_mul h))
  have hh : mob (e*s) = 0 := by
    rw [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h];simp
  have hu : Zero.coeff (e*s) = 0 := by simp [Zero.coeff,hh]
  exact hu.le.trans (mul_nonneg (coeff_nonneg e) (coeff_nonneg s))

lemma coeff_price (e : ℕ) : Zero.coeff e * e ≤ tau e := by
  refine (mul_le_mul_of_nonneg_right (coeff_small _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm,← div_eq_mul_inv]
  exact card_price _

lemma row_weight (e s : ℕ) : |weight (s*e) e| ≤ tau e * Zero.coeff s := by
  rw [weight,abs_mul,abs_of_nonneg (coeff_nonneg _),abs_mul,Nat.abs_cast,mul_comm s e]
  exact (mul_le_mul (coeff_sub _ _)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (Zero.mob_le _))
    (by positivity) (mul_nonneg (coeff_nonneg _) (coeff_nonneg _))).trans
      (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right (coeff_price _) (coeff_nonneg _))

def short (e X Y : ℕ) := (Ioc X Y).filter fun q => e ∣ q

lemma weight_short (he : 1 ≤ e) (X Y : ℕ) :
    ∑ q ∈ short e X Y, |weight q e| ≤
    tau e * ∑ s ∈ Ioc (X/e) (Y/e), Zero.coeff s := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (s:=Ioc (X/e) (Y/e)) (fun s _ => row_weight e s))
  refine le_of_eq (Eq.symm (sum_bij (fun s _ => s*e) ?_ ?_ ?_ ?_))
  · intro s hs
    have hh := mem_Ioc.mp hs
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul he).mp hh.1,
      (Nat.le_div_iff_mul_le he).mp hh.2⟩,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right he h
  · intro q hq
    obtain ⟨hx,hd⟩ := mem_filter.mp hq
    have hh := Nat.div_mul_cancel hd
    refine ⟨q/e,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul he).mpr ?_,
      Nat.div_le_div_right (mem_Ioc.mp hx).2⟩,hh⟩
    rw [hh];exact (mem_Ioc.mp hx).1
  intro _ _
  rfl

#print axioms coeff_sub
#print axioms row_weight
#print axioms weight_short

end ZwsAudit.Marked
end
