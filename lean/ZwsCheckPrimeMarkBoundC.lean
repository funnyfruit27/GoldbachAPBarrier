import ZwsCheckPrimeMarkBlockRate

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

def Ticket (n z X : ℕ) (C : ℝ) : Prop :=
  ∀ R : ℕ, 0 < R → beyond z R → R^2 ≤ n →
    ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n z p) →
      (∀ p ∈ U, R ∣ p ∧ beyond X (p/R)) → U.card * log n ^ 2 ≤ C / R

lemma bill_one (hc : 0 ≤ C) (hh : Ticket n z X C) (hg : ∀ p ∈ U, Twins.both n z p)
    (A W : Finset ℕ) (r : ℕ) :
    ∑ p ∈ U, rent n X p A W r * log n ^ 2 ≤
      C * taxed A * taxed W * (r:ℝ)⁻¹ := by
  let R := modulus A*r*modulus W
  let S := U.filter (rented n X R)
  have h0 : (S.card:ℝ) * log n^2 ≤ C / R := by
    by_cases hx : S.Nonempty
    · obtain ⟨p,hp⟩ := hx
      obtain ⟨hu,hm,hd,_⟩ := mem_filter.mp hp
      have ht := hg p hu
      have hr := Nat.pos_of_dvd_of_pos hd ht.1
      exact hh R hr (fun q hs hq => ht.2.2.1 q hs (hq.trans hd)) hm S
        (fun t ht' => hg t (mem_filter.mp ht').1) (fun _ hs => (mem_filter.mp hs).2.2)
    rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,zero_mul]
    positivity
  simp only [rent,ite_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul]
  have he := mul_le_mul_of_nonneg_right h0
    (by positivity : 0 ≤ ((16:ℝ)⁻¹)^(A.card+W.card))
  change (S.card:ℝ) * _ ≤ _
  rw [show (S.card:ℝ) * (((16:ℝ)⁻¹)^(A.card+W.card)*log n^2) =
    S.card * log n^2 * ((16:ℝ)⁻¹)^(A.card+W.card) by ring]
  refine he.trans_eq ?_
  simp only [taxed,R,pow_add,Nat.cast_mul,div_eq_mul_inv,mul_inv]
  ring

lemma bill_all (hc : 0 ≤ C) (hh : Ticket n z X C)
    (hg : ∀ p ∈ U, Twins.both n z p) (h1 : ∀ t : ℕ, 0 < t →
      ridge (standard n) D X t ≤ T) :
    ∑ p ∈ U, revenue n z X D p * log n^2 ≤ C * feePool z n ^ 2 * T := by
  let V := later z n
  have ht (A : Finset ℕ) (ha : A ∈ V.powerset) : 0 < modulus A :=
    mod_pos fun _ h => later_prime z n _ (mem_powerset.mp ha h)
  rw [sq (feePool z n),feePool,← mul_assoc,mul_sum]
  simp only [revenue,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun A ha => ?_
  rw [mul_right_comm C _ (taxed A)]
  rw [mul_sum,sum_mul,sum_comm]
  refine sum_le_sum fun W _ => ?_
  rw [sum_comm]
  refine (sum_le_sum fun r _ => bill_one hc hh hg A W r).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h1 _ (ht A ha))
    (mul_nonneg (mul_nonneg hc (taxed_nn _)) (taxed_nn _))

#print axioms bill_one
#print axioms bill_all

end ZwsAudit.PrimeMark
end
