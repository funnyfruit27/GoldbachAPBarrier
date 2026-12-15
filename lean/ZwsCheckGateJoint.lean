import ZwsCheckGateSmall
import ZwsCheckGatePair

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/- The amounts in this file are the actual positive sums over one common
central half-window. There is no maximization over the even target. -/
def group (n j : ℕ) := (pool n).filter fun m => Squarefree m ∧ Grid.rank m = j
def observed (n j : ℕ) := amount n (group n j)

lemma split_saved (n : ℕ) : amount n (saved n) =
    amount n (genuine n) + amount n (jointSet n) := by
  unfold amount genuine jointSet
  rw [← mul_add,sum_filter_add_sum_filter_not]

lemma split_joint (n : ℕ) : amount n (jointSet n) = observed n 2 + observed n 3 := by
  unfold observed group amount jointSet saved
  simp only [filter_filter,sum_filter, ← mul_add,← sum_add_distrib]
  apply congrArg (fun t => log n * t)
  apply sum_congr rfl
  intro m hm
  have hp : m.Prime ↔ Grid.rank m = 1 := by
    rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,ArithmeticFunction.cardFactors_apply]
    rfl
  simp only [hp]
  unfold Grid.rank
  have h0 : m.primeFactorsList.length ≠ 0 := by
    intro hz
    have hm' := (pool_info hm).1
    have he := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [List.length_eq_zero_iff.mp hz,List.prod_nil] at he
    omega
  by_cases h2 : m.primeFactorsList.length = 2
  · simp [h2]
  by_cases h3 : m.primeFactorsList.length = 3
  · simp [h3]
  rcases (by omega : m.primeFactorsList.length = 1 ∨ 3 < m.primeFactorsList.length) with he|he
  · simp [he]
  · simp [h2,h3,not_le.mpr he]

lemma split_thick (n : ℕ) : amount n (thick n) = observed n 4 + observed n 5 := by
  unfold observed group amount thick Grid.rank
  rw [sum_filter,sum_filter,sum_filter,← mul_add,← sum_add_distrib]
  apply congrArg (fun t => log n * t)
  apply sum_congr rfl
  intro m hm
  have hc := at_most_five hm
  rcases lt_or_ge m.primeFactorsList.length 4 with ht|ht
  · simp [Nat.not_le.mpr ht,show m.primeFactorsList.length ≠ 4 by omega,
      show m.primeFactorsList.length ≠ 5 by omega]
  rcases (by omega : m.primeFactorsList.length=4 ∨ m.primeFactorsList.length=5) with hh|hh
  · simp [hh]
  · simp [hh]

theorem saved_lower (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      263/100 * bench n < amount n (saved n) ∧
      263/100 * bench n < ((saved n).card:ℝ) * log n^2 := by
  filter_upwards [hs, thick_bound hg, thin_bound, eventually_ge_atTop 72] with n h h3 hsq hn ev
  have hi : 367/125 * bench n ≤ amount n (pool n) := h ev
  rw [amount_split] at hi
  have hh : 263/100 * bench n < amount n (saved n) := by
    linarith only [hi, h3 ev, hsq ev, Hinge.bench_pos hn ev]
  exact ⟨hh,hh.trans_le (amount_upper n _)⟩

theorem total_lower (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      1467/500 * bench n ≤ observed n 2 + observed n 3 + observed n 4 + observed n 5 := by
  filter_upwards [hs,thin_bound,eventually_ge_atTop 72,logNatTop.eventually_ge_atTop 10]
    with n h hsq hn hl ev hc
  have hi : 367/125 * bench n ≤ amount n (pool n) := h ev
  rw [amount_split,split_thick,split_saved,split_joint] at hi
  linarith only [hi,hsq ev,genuine_bound hn ev hl hc]

theorem joint_lower (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      2629/1000 * bench n < observed n 2 + observed n 3 ∧
      2629/1000 * bench n < ((jointSet n).card:ℝ) * log n^2 := by
  filter_upwards [saved_lower hg hs, eventually_ge_atTop 72,logNatTop.eventually_ge_atTop 10]
    with n h hn hl ev hc
  have hi := (h ev).1
  rw [split_saved] at hi
  have hh : 2629/1000 * bench n < amount n (jointSet n) := by
    linarith only [hi,genuine_bound hn ev hl hc]
  exact ⟨hh.trans_eq (split_joint n),hh.trans_le (amount_upper n _)⟩

#print axioms split_saved
#print axioms split_joint
#print axioms split_thick
#print axioms saved_lower
#print axioms total_lower
#print axioms joint_lower

end ZwsAudit.Gate
end
