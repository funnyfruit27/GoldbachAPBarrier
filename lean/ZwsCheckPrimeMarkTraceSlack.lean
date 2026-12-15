import ZwsCheckPrimeMarkTraceFull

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

lemma distort_row (h : frameAt n) (D : ℕ) (t : ℝ) (y : ZMod q) :
    gridResidue n (distort n D t) y = gridResidue n (factor D) y +
      t * (gridResidue n ZwsAudit.theta ((n:ZMod q)-y) -
        gridResidue n (factor D) ((n:ZMod q)-y)) := by
  rw [←flip_table h,←flip_table h]
  simp only [gridResidue,distort,reflectSeq,mul_sub,mul_sum,←sum_sub_distrib,
    ←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : (p:ZMod q) = y <;> simp [hp]

theorem distort_table (h : frameAt n) (hd : 1 ≤ D) (hc : TableAll n ZwsAudit.theta C)
    (t : ℝ) :
    TableAll n (distort n D t) (traceLoss n D + |t| * (C+traceLoss n D)) := by
  intro q hq y
  have hz := trace_all (by have := h.large;omega : 1 ≤ n) hd q hq
  rw [distort_row h,add_sub_right_comm]
  refine (abs_add_le ..).trans (add_le_add (hz y) ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub_le _ (stripMain n ((n:ZMod q)-y)) _).trans
    (add_le_add (hc q hq _) ?_)
  rw [abs_sub_comm]
  exact hz _

lemma theta_strip_mass (h : TableAll n ZwsAudit.theta C) :
    |(∑ p ∈ central n, ZwsAudit.theta p) - (central n).card| ≤ C := by
  have hh := h 1 le_rfl (0:ZMod 1)
  rw [show (0:ZMod 1) = ((0:ℕ):ZMod 1) by simp,stripMain_nat] at hh
  simpa [gridResidue,localMass,Subsingleton.elim (α:=ZMod 1) _ 0] using hh

lemma align_one (h : frameAt n) (hd : D ≤ Coupled.start n)
    (hl : levelSum D ≤ log n - 1 - log n/4) (hp : p ∈ central n) :
    log n/4 * ZwsAudit.theta p ≤ (ZwsAudit.theta p - factor D p)*ZwsAudit.theta p := by
  by_cases hpr : p.Prime
  · have hn : 1 ≤ n := by have := h.large;omega
    rw [Coupled.central_eq hn] at hp
    have hx := (zone_window hn hp).1
    have hh := at_prime hpr (hd.trans_lt (mem_Ioc.mp hp).1)
    rw [hh,ZwsAudit.theta,ite_eq_left hpr]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hx,h.high])
  simp [ZwsAudit.theta,hpr]

theorem aligned_lower (h : frameAt n) (hd : D ≤ Coupled.start n)
    (hl : levelSum D ≤ log n - 1 - log n/4) (hc : TableAll n ZwsAudit.theta C)
    (he : C ≤ (n:ℝ)/20) : (n:ℝ)*log n/32 ≤ alignedValue n D := by
  have hn : 1 ≤ n := by have := h.large;omega
  have h1 : (n:ℝ) ≤ 5*(central n).card := by
    rw [Coupled.central_eq hn,Nat.card_Ioc,Coupled.start,Coupled.stop]
    exact_mod_cast (show n ≤ 5*(5*n/8-(3*n-1)/8) by have := h.large;omega)
  have h2 : (n:ℝ)/8 ≤ ∑ p ∈ central n, ZwsAudit.theta p := by
    linarith only [h1,he,(abs_le.mp (theta_strip_mass hc)).1,Nat.cast_nonneg (α:=ℝ) n]
  apply le_trans _ (sum_le_sum (s:=central n) fun _ hp => align_one h hd hl hp)
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h2 (by linarith only [h.high] : 0 ≤ log n)]

#print axioms distort_row
#print axioms distort_table
#print axioms theta_strip_mass
#print axioms align_one
#print axioms aligned_lower

end ZwsAudit.PrimeMark
end
