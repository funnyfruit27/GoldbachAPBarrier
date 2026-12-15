import ZwsCheckProductBoxFilters

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

def corridor (y n : ℕ) : Prop := 6*sizeAt y < n ∧ n ≤ 10*sizeAt y

lemma room_lower (h : corridor y n) : y^64 ≤ n := by
  unfold corridor sizeAt at h
  omega

lemma room_upper (hy : 10 ≤ y) (h : corridor y n) : n ≤ y^66 := by
  refine h.2.trans ?_
  have hh : 10 ≤ y^2 := hy.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  exact (Nat.mul_le_mul_right _ hh).trans_eq (by unfold sizeAt; rw [← pow_add])

lemma room_logs (hy : 10 ≤ y) (h : corridor y n) :
    0 < log (sizeAt y) ∧ log (sizeAt y) ≤ log n ∧ log n ≤ 66*log y := by
  have hx : 1 < sizeAt y := by
    have hu := Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) y
    unfold sizeAt
    omega
  refine ⟨log_pos (by exact_mod_cast hx),log_order (room_lower h),?_⟩
  have h1 : log n ≤ log (y^66:ℕ) := log_order (room_upper hy h)
  rw [Nat.cast_pow,log_pow] at h1
  exact_mod_cast h1

lemma main_cut (hy : 10 ≤ y) (h : corridor y n) :
    y^15 ≤ standard n ∧ standard n ≤ y^17 := by
  have hh : 1 ≤ y := by omega
  rw [std_cut]
  have ht := brackets n 2
  constructor
  · by_contra! hc
    have hx := Nat.pow_le_pow_left (Nat.succ_le_of_lt hc) (2^2)
    have h2 : (y^15)^(2^2) ≤ n := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hh (by decide)).trans (room_lower h)
    exact ht.2.not_ge (hx.trans h2)
  by_contra! hc
  have h3 : n ≤ (y^17)^(2^2) := by
    rw [← pow_mul]
    exact (room_upper hy h).trans (Nat.pow_le_pow_right hh (by decide))
  exact (Nat.pow_lt_pow_left hc (by decide : (2^2:ℕ) ≠ 0)).not_ge (ht.1.trans h3)

lemma small_root (hy : 10 ≤ y) (h : corridor y n) (hi : 7 ≤ i) :
    Twins.cut n i ≤ y := by
  have hu : 66 ≤ 2^i := le_trans (by decide : 66 ≤ (2:ℕ)^7)
    (Nat.pow_le_pow_right (by decide) hi)
  by_contra! hx
  have hq := Nat.pow_lt_pow_left hx (by positivity : (2:ℕ)^i ≠ 0)
  exact hq.not_ge (((brackets n i).1.trans (room_upper hy h)).trans
    (Nat.pow_le_pow_right (by omega) hu))

lemma small_border (hy : 10 ≤ y) (h : corridor y n) (i : ℕ) :
    Crown.border n i ≤ y := by
  have hu : 66 ≤ Crown.degree i := by unfold Crown.degree depthAt;omega
  by_contra! hx
  have hq := Nat.pow_lt_pow_left hx (by omega : Crown.degree i ≠ 0)
  exact hq.not_ge (((Crown.border_upper n i).trans (room_upper hy h)).trans
    (Nat.pow_le_pow_right (by omega) hu))

#print axioms room_logs
#print axioms main_cut
#print axioms small_root
#print axioms small_border

end ZwsAudit.ProductBox
end
