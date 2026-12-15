import ZwsCheckQuintOdd

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def composite (n a b : ℕ) := ∑ p ∈ samples a b, logWeight p * splitScore (n-p)

lemma signal_eq (hw : Window n a b) :
    signal n a b = exactPairs n a b + composite n a b := by
  rw [signal,composite,exactPairs,Balance.response,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have h1 := hw.upper
  have h2 := hw.large
  rw [split_exact (by omega : 1<n-p),mul_add]

def recovery (n : ℕ) :=
  2 * (model n (n/2) (5*n/8) - composite n (n/2) (5*n/8)) + ZwsAudit.theta (n/2)^2

def offset (n : ℕ) :=
  recovery n - n * ZwsAudit.threshold n

lemma true_difference (hw : Window n (n/2) (5*n/8)) (ev : Even n) :
    n * (centralMass n - ZwsAudit.threshold n) - offset n =
      2 * correction n (n/2) (5*n/8) := by
  have hn := hw.large
  rw [offset,recovery,mul_sub,reflected_all (by omega : 1 ≤ n) ev,← identity hw,signal_eq hw]
  ring

theorem estimate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      |n * (centralMass n - ZwsAudit.threshold n) - offset n| ≤ asymPrice C n := by
  obtain ⟨D,hD,hr⟩ := uniform g
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [hr,whole_window] with n h hw ev
  have hw' := (hw ev).1
  rw [true_difference hw' ev,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← identity hw']
  exact (mul_le_mul_of_nonneg_left (h _ _ hw') (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold asymPrice;ring)

#print axioms signal_eq
#print axioms true_difference
#print axioms estimate

end ZwsAudit.Quint
end
