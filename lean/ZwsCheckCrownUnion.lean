import ZwsCheckCrownFrames

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

lemma over_union (W : Finset ℕ) (f : Finset ℕ → ℝ) :
    (∑ S ∈ W.powerset, ∑ T ∈ W.powerset, f (S ∪ T)) =
      ∑ V ∈ W.powerset, (3:ℝ)^V.card * f V := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | @insert q W hq ih =>
    have hh := ih (fun T => f (insert q T))
    rw [sum_powerset_insert hq,sum_powerset_insert hq (fun V => (3:ℝ)^V.card * f V)]
    simp only [sum_powerset_insert hq,Finset.insert_union,Finset.union_insert,Finset.insert_idem,
      sum_add_distrib]
    rw [ih f]
    rw [hh]
    have he : (∑ V ∈ W.powerset, (3:ℝ)^(insert q V).card * f (insert q V)) =
        3 * ∑ V ∈ W.powerset, (3:ℝ)^V.card * f (insert q V) := by
      rw [mul_sum]
      refine sum_congr rfl fun V hV => ?_
      rw [card_insert_of_notMem (fun h => hq (mem_powerset.mp hV h)),pow_succ]
      ring
    rw [he]
    ring

def reciprocalMass (W : Finset ℕ) :=
  ∑ S ∈ W.powerset, ∑ T ∈ W.powerset, (modulus (S ∪ T):ℝ)⁻¹

theorem price_union (W : Finset ℕ) :
    reciprocalMass W = ∏ q ∈ W, (1+3/(q:ℝ)) := by
  rw [reciprocalMass,over_union W (fun U => (modulus U:ℝ)⁻¹),prod_one_add]
  refine sum_congr rfl fun V _ => ?_
  rw [prod_div_distrib,prod_const,modulus,Nat.cast_prod,div_eq_mul_inv]

#print axioms over_union
#print axioms price_union

end ZwsAudit.Crown
end
