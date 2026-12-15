import ZwsCheckPrimeMarkBandFinal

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

def diffAt (f : Finset ℕ → ℝ) (S : Finset ℕ) :=
  ∑ U ∈ S.powerset, (-1:ℝ)^(S.card-U.card) * f U

def fewest (h : ℕ) (S : Finset ℕ) :=
  S.filter fun q => (S.filter (· < q)).card < h

def prefixStable (h : ℕ) (f : Finset ℕ → ℝ) : Prop :=
  ∀ (S : Finset ℕ) (q : ℕ), (∀ p ∈ S, p < q) → h ≤ S.card → f (insert q S) = f S

@[simp] lemma fewest_empty (k : ℕ) : fewest k ∅ = ∅ := by simp [fewest]

@[simp] lemma diffAt_empty (f : Finset ℕ → ℝ) : diffAt f ∅ = f ∅ := by simp [diffAt]

lemma fewest_stop (hq : ∀ p ∈ U, p < q) (hc : h ≤ U.card) :
    fewest h (insert q U) = fewest h U := by
  have hp : q ∉ U := fun ht => (hq q ht).false
  ext t
  rw [fewest,fewest,mem_filter,mem_filter,mem_insert]
  by_cases ht : t = q
  · subst t
    rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem hq]
    simp [hp,hc.not_gt]
  rw [or_iff_right ht]
  refine and_congr_right fun hu => ?_
  rw [filter_insert,ite_eq_right (hq _ hu).not_gt]

lemma prefix_stable (h : ℕ) (f : Finset ℕ → ℝ) :
    prefixStable h fun S => f (fewest h S) :=
  fun _ _ hq hc => congrArg f (fewest_stop hq hc)

lemma diffAt_insert (hq : q ∉ U) (f : Finset ℕ → ℝ) :
    diffAt f (insert q U) = diffAt (fun S => f (insert q S) - f S) U := by
  unfold diffAt
  rw [sum_powerset_insert hq,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hh := mem_powerset.mp hS
  have ht := card_le_card hh
  rw [card_insert_of_notMem hq,card_insert_of_notMem (mt (@hh q) hq),
    show U.card+1-S.card=U.card-S.card+1 by omega,
    show U.card+1-(S.card+1)=U.card-S.card by omega,pow_succ]
  ring

theorem diffAt_invert (f : Finset ℕ → ℝ) (U : Finset ℕ) :
    ∑ S ∈ U.powerset, diffAt f S = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert q U hq ih =>
    rw [sum_powerset_insert hq,ih]
    have ha : ∀ S ∈ U.powerset, diffAt f (insert q S) =
        diffAt (fun T => f (insert q T) - f T) S := fun S hS =>
      diffAt_insert (fun h => hq (mem_powerset.mp hS h)) _
    rw [sum_congr rfl ha,ih]
    ring

#print axioms fewest_empty
#print axioms diffAt_empty
#print axioms fewest_stop
#print axioms prefix_stable
#print axioms diffAt_insert
#print axioms diffAt_invert

end ZwsAudit.PrimeMark
end
