import ZwsCheckTwinsResidue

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

def tests (z : ℕ) : Finset ℕ := (selbergPrimeProd z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ z)

lemma tests_count (z : ℕ) : (tests z).card ≤ z := by
  have hh : tests z ⊆ Icc 1 z := fun _ hd => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,Nat.cast_le.mp (mem_filter.mp hd).2⟩
  exact (card_le_card hh).trans_eq (by rw [Nat.card_Icc];omega)

lemma single_charge (hm : 1 ≤ m) (hr : beyond z m) (hd : d ∈ tests z) (he : e ∈ tests z)
    (h c : ℕ) : |(lineSieve h m c z).rem (d.lcm e)| ≤ 5*(z:ℝ)^2 := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  obtain ⟨hf,hg⟩ := mem_filter.mp he
  have hi := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hf)
  have hl : d.lcm e ≤ d*e := Nat.le_of_dvd
    (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hf))
    (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  refine (line_rem hm hr hi h c).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [sq]
  exact (Nat.cast_le.mpr hl).trans (by rw [Nat.cast_mul];exact mul_le_mul hb hg (by positivity) (by positivity))

set_option maxHeartbeats 500000 in
theorem sieve_budget (hm : 1 ≤ m) (hr : beyond z m) (hz : 1 ≤ z) (h c : ℕ) :
    (lineSieve h m c z).siftedSum ≤ (h:ℝ)/m / selbergG (goldbachSieve h z) z + 5*(z:ℝ)^4 := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hh := selberg_upper_bound_simple (lineSieve h m c z) hz'
  rw [same_G] at hh
  have ha : (lineSieve h m c z).totalMass = (h:ℝ)/m := rfl
  rw [ha] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have he : ∑ d ∈ tests z, ∑ e ∈ tests z, |(lineSieve h m c z).rem (d.lcm e)| ≤
      ∑ _d ∈ tests z, ∑ _e ∈ tests z, 5 * (z:ℝ)^2 :=
    sum_le_sum fun _ hd => sum_le_sum fun _ hu => single_charge hm hr hd hu h c
  refine he.trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (tests_count z)
  exact (mul_le_mul hx (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 5*(z:ℝ)^2))
    (by positivity) (by positivity)).trans_eq (by ring)

#print axioms tests_count
#print axioms single_charge
#print axioms sieve_budget

end ZwsAudit.Twins
end
