import ZwsCheckPivotAtom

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

def width (n Q z : ℕ) (b : Bool) := 5 * (z:ℝ)^4 * (Q:ℝ)^2 * gainAt n b ^ 2

lemma one_cost (hq : Q ≤ n) (hu : u ∈ tests z) (hv : v ∈ tests z)
    (b c : Bool) (h : ℕ) :
    |(quadraticSieve (coefAt z b) Q h z c).rem (u.lcm v)| ≤
      (Q:ℝ)^2 * (gainAt n b ^ 2 * (5*(z:ℝ)^2)) := by
  rw [remainders]
  have he : (∑ _d ∈ Icc 1 Q, ∑ _e ∈ Icc 1 Q,
      gainAt n b ^ 2 * (5*(z:ℝ)^2)) = (Q:ℝ)^2 * (gainAt n b ^ 2 * (5*(z:ℝ)^2)) := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    ring
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ he.le)
  exact sum_le_sum fun _ hd => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ ht => one_remainder hq hd ht hu hv b _ _)

theorem weighted_budget (hq : Q ≤ n) (hz : 1 ≤ z) (b c : Bool) (h : ℕ) :
    (quadraticSieve (coefAt z b) Q h z c).siftedSum ≤
      h * gcdForm (coefAt z b) Q / selbergG (goldbachSieve h z) z + width n Q z b := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hh := selberg_upper_bound_simple (quadraticSieve (coefAt z b) Q h z c) hz'
  rw [same_height] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have he : ∑ u ∈ tests z, ∑ v ∈ tests z,
       |(quadraticSieve (coefAt z b) Q h z c).rem (u.lcm v)| ≤
      ∑ _u ∈ tests z, ∑ _v ∈ tests z,
        (Q:ℝ)^2 * (gainAt n b ^ 2 * (5*(z:ℝ)^2)) :=
    sum_le_sum fun _ hu => sum_le_sum fun _ hv => one_cost hq hu hv b c h
  refine he.trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (tests_count z)
  refine (mul_le_mul hx (mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ (Q:ℝ)^2 * (gainAt n b ^ 2 * (5*(z:ℝ)^2))))
    (by positivity) (by positivity)).trans_eq ?_
  unfold width
  ring

#print axioms one_cost
#print axioms weighted_budget

end ZwsAudit.Pivot
end
