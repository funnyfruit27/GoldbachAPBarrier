import ZwsCheckGatePopulation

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

/- The comparison is over actual integers, with no approximation of the two
sample sizes by a conjectural main term. -/
def panel (n : ℕ) := population n 1 ∪ population n 2

def drift (n : ℕ) := log n * ∑ m ∈ panel n, (theta (n-m) - sigma n)

def cost (n : ℕ) := log n * ((panel n).card:ℝ) * sigma n

theorem sep (n : ℕ) : Disjoint (population n 1) (population n 2) := by
  apply disjoint_left.mpr
  intro m h1 h2
  have h := (mem_filter.mp h1).2
  have h' := (mem_filter.mp h2).2
  omega

theorem cost_split (n : ℕ) :
    cost n = reference n 1 + reference n 2 := by
  unfold cost panel reference
  rw [card_union_of_disjoint (sep n),Nat.cast_add]
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem drift_split (n : ℕ) : drift n = excess n 1 + excess n 2 := by
  unfold drift excess panel
  rw [sum_union (sep n),mul_add]

theorem drift_eq (n : ℕ) : drift n = amount n (panel n) - cost n := by
  unfold drift amount cost
  rw [sum_sub_distrib,mul_sub,sum_const,nsmul_eq_mul,mul_assoc]

theorem total_amount (n : ℕ) :
    amount n (panel n) = amount n (population n 1) + amount n (population n 2) := by
  unfold amount panel
  rw [sum_union (sep n),mul_add]

theorem model_upper :
    ∀ᶠ n : ℕ in atTop, Even n → cost n < 23/10 * bench n := by
  filter_upwards [population_cap 1 (by norm_num : (0:ℝ) < 1/2000),
    population_cap 2 (by norm_num : (0:ℝ) < 1/2000),eventually_ge_atTop 72] with n h1 h2 hn ev
  have hb := Hinge.bench_pos hn ev
  rw [cost_split]
  linarith only [h1 ev,h2 ev,mul_lt_mul_of_pos_right two hb,mul_lt_mul_of_pos_right three hb]

theorem amount_floor (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      2629/1000 * bench n < amount n (panel n) := by
  filter_upwards [joint_lower hg hs,eventually_ge_atTop 16] with n hh hn ev hc
  rw [total_amount]
  exact (hh ev hc).1.trans_le (add_le_add (population_floor hn ev 1) (population_floor hn ev 2))

theorem excess_forced (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      329/1000 * bench n < drift n ∧ 57/50 * cost n < amount n (panel n) := by
  filter_upwards [model_upper,amount_floor hg hs,eventually_ge_atTop 72] with n hu hl hn ev hc
  rw [drift_eq]
  constructor <;> linarith only [hu ev,hl ev hc,Hinge.bench_pos hn ev]

theorem one_class (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      57/50 * reference n 1 < amount n (population n 1) ∨
      57/50 * reference n 2 < amount n (population n 2) := by
  filter_upwards [excess_forced hg hs] with n h ev hc
  have h' := (h ev hc).2
  rw [cost_split,total_amount] at h'
  by_contra! hn
  linarith only [hn.1,hn.2,h']

#print axioms sep
#print axioms cost_split
#print axioms drift_split
#print axioms drift_eq
#print axioms total_amount
#print axioms model_upper
#print axioms amount_floor
#print axioms excess_forced
#print axioms one_class

end ZwsAudit.Gate
end
