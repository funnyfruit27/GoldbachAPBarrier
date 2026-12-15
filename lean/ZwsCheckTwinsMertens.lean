import ZwsCheckTwinsWeighted

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def later (z y : ℕ) := Cap.primesTo y \ Cap.primesTo z

lemma later_prime (z y : ℕ) : ∀ q ∈ later z y, Nat.Prime q :=
  fun _ hq => (mem_filter.mp (Finset.mem_sdiff.mp hq).1).2

lemma in_later : q ∈ later z y ↔ q.Prime ∧ z < q ∧ q ≤ y := by
  simp only [later,Cap.primesTo,Finset.mem_sdiff,mem_filter,mem_Icc]
  by_cases hp : Nat.Prime q
  · have := hp.two_le
    simp only [hp,true_and,and_true]
    omega
  simp [hp]

theorem prime_price :
    ∃ C : ℝ, 0 < C ∧ ∀ {z y : ℕ}, 4 ≤ z → z ≤ y →
      ∑ q ∈ later z y, (q:ℝ)⁻¹ ≤ C + log (log y / log z) := by
  obtain ⟨M,_,C,hC,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have h0 (d : ℕ) (hd : 3 ≤ d) :
      |(∑ p ∈ Cap.primesTo d, (p:ℝ)⁻¹) - (log (log d)+M)| ≤ C/log d := by
    refine le_trans (le_of_eq ?_) (h d hd).2.1
    simp only [one_div,Cap.primesTo,Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq]
  have hh := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have h1 (d : ℕ) (hd : 3 ≤ d) :
      |(∑ p ∈ Cap.primesTo d, (p:ℝ)⁻¹) - (log (log d)+M)| ≤ C/log 3 :=
    (h0 d hd).trans (div_le_div_of_nonneg_left hC.le hh
      (Real.log_le_log (by norm_num) (by exact_mod_cast hd)))
  refine ⟨2*(C/log 3),by positivity,?_⟩
  intro z y hz hy
  have hs : Cap.primesTo z ⊆ Cap.primesTo y :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hy)
  have hz1 := Real.log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
  have hy1 := Real.log_pos (show (1:ℝ) < y by exact_mod_cast (by omega : 1 < y))
  rw [later,sum_sdiff_eq_sub hs,Real.log_div hy1.ne' hz1.ne']
  linarith only [(abs_le.mp (h1 y (by omega))).2,(abs_le.mp (h1 z (by omega))).1]

#print axioms later_prime
#print axioms in_later
#print axioms prime_price

end ZwsAudit.Twins
end
