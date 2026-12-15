import ZwsCheckPrimeMarkTraceRows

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

def stripMain (n : ℕ) {q : ℕ} (y : ZMod q) :=
  ((central n).card:ℝ) * (if IsUnit y then (q.totient:ℝ)⁻¹ else 0)

def TableNear (n Q : ℕ) (w : ℕ → ℝ) (C : ℝ) :=
  ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ y : ZMod q, |gridResidue n w y - stripMain n y| ≤ C

def TableAll (n : ℕ) (w : ℕ → ℝ) (C : ℝ) :=
  ∀ q : ℕ, 1 ≤ q → ∀ y : ZMod q, |gridResidue n w y - stripMain n y| ≤ C

def traceLoss (n D : ℕ) := 32*(D:ℝ) + n/(D:ℝ)

lemma stripMain_nat (n B q : ℕ) : stripMain n (B:ZMod q) =
    ((central n).card:ℝ) * localMass B q := by
  simp only [stripMain,localMass,ZMod.isUnit_iff_coprime]

lemma grid_lift (hq : 1 ≤ q) (n : ℕ) (y : ZMod q) : ∃ B : ℕ, n ≤ B ∧ (B:ZMod q) = y := by
  let _ : NeZero q := ⟨by omega⟩
  refine ⟨y.val+n*q,?_,by simp⟩
  exact (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_add_left ..)

lemma grid_nat (hn : 1 ≤ n) (hb : n ≤ B) (w : ℕ → ℝ) (q : ℕ) :
    gridResidue n w (B:ZMod q) =
      ∑ p ∈ Ioc (Coupled.start n) (Coupled.stop n), divides q (B-p) * w p := by
  rw [gridResidue,Coupled.central_eq hn]
  refine sum_congr rfl fun p hp => ?_
  have hx := (zone_pair hp).1.trans hb
  simp only [ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' hx,divides,ite_mul,one_mul,zero_mul]

lemma trace_rows (ha : a ≤ b) (hb : b ≤ n) (hn : n ≤ B) (hq : 1 ≤ q) (hd : 1 ≤ D) :
    |∑ p ∈ Ioc a b, (divides q (B-p) * factor D p - localMass B q)| ≤ traceLoss n D := by
  have ht : stable a b (fun p => divides q (B-p) * factor D p - partialLocal B q D)
      (16*D*2) := by
    intro j h1 h2
    simp_rw [projection_error]
    rw [block_swap D (Ioc a j) (fun p i => Coupled.delta B q i p)]
    exact trace_bound (by norm_num) (fun _ he =>
      crt_count hq (mem_Icc.mp he).1 h1 (h2.trans (hb.trans hn)))
  have hl : Tune.length a b ≤ (n:ℝ) := by
    rw [Tune.length,Nat.card_Ioc]
    exact Nat.cast_le.mpr ((Nat.sub_le ..).trans hb)
  have hu := trace_tail hq hd B
  rw [abs_sub_comm] at hu
  apply (ht.change hu b ha le_rfl).trans
  rw [traceLoss,←mul_div_assoc,mul_one]
  apply add_le_add (by linarith)
  exact div_le_div_of_nonneg_right hl (by positivity)

theorem trace_all (hn : 1 ≤ n) (hd : 1 ≤ D) :
    TableAll n (factor D) (traceLoss n D) := by
  intro q hq y
  obtain ⟨B,hB,rfl⟩ := grid_lift hq n y
  have hx := trace_rows (Coupled.full n).sorted
    (by unfold Coupled.stop;omega : Coupled.stop n ≤ n) hB hq hd
  rw [grid_nat hn hB,stripMain_nat,Coupled.central_eq hn]
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul] using hx

#print axioms stripMain_nat
#print axioms grid_lift
#print axioms grid_nat
#print axioms trace_rows
#print axioms trace_all

end ZwsAudit.PrimeMark
end
