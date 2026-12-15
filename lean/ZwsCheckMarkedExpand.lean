import ZwsCheckMarkedNorm

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {f : ℕ → ℕ → ℝ}

lemma root_le (Q : ℕ) : Nat.sqrt Q ≤ Q :=
  Nat.sqrt_le_self _

lemma root_pos (h : 1 ≤ Q) : 1 ≤ Nat.sqrt Q := Nat.le_sqrt.mpr (by simpa using h)

def cell (n a b Q M K : ℕ) (f : ℕ → ℕ → ℝ) (e d : ℕ) :=
  table Q M K f e d * bothAt n a b Q e d

lemma row_expansion (n a b Q M K : ℕ) (f : ℕ → ℕ → ℝ) :
    approximation n a b Q M K f =
      ∑ e ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, cell n a b Q M K f e d := by
  simp only [approximation,matrixValue,stencil,cell,bothAt,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun p _ => by ring

theorem restrict_table (n a b Q M K : ℕ) (f : ℕ → ℕ → ℝ) :
    approximation n a b Q M K f =
      ∑ e ∈ Icc 1 (Nat.sqrt Q), ∑ d ∈ Icc 1 (Nat.sqrt Q), cell n a b Q M K f e d := by
  have hs : Icc 1 (Nat.sqrt Q) ⊆ Icc 1 Q := Icc_subset_Icc_right (root_le _)
  rw [row_expansion]
  symm
  refine Eq.trans ?_ (sum_subset hs (f:=fun e => ∑ d ∈ Icc 1 Q, cell n a b Q M K f e d) ?_)
  · refine sum_congr rfl fun e _ => sum_subset hs fun d hd hu => ?_
    have hv : ¬(e ≤ Nat.sqrt Q ∧ d ≤ Nat.sqrt Q) :=
      fun he => hu (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,he.2⟩)
    rw [cell,table_vanish M K hv,zero_mul]
  intro e he hu
  exact sum_eq_zero fun d _ => by
    have hv : ¬(e ≤ Nat.sqrt Q ∧ d ≤ Nat.sqrt Q) :=
      fun hh => hu (mem_Icc.mpr ⟨(mem_Icc.mp he).1,hh.1⟩)
    rw [cell,table_vanish M K hv,zero_mul]

lemma sum_head (hd : 1 ≤ D) (v : ℕ → ℝ) :
    ∑ e ∈ Icc 1 D, v e = v 1 + ∑ e ∈ Icc 2 D, v e := by
  have he : Icc 1 D = insert 1 (Icc 2 D) := by ext; simp only [mem_insert,mem_Icc];omega
  rw [he,sum_insert (by simp)]

theorem center_out (hf : admissible f) (hq : 1 ≤ Q) (n a b M K : ℕ) :
    approximation n a b Q M K f - bothAt n a b Q 1 1 =
      (∑ d ∈ Icc 2 (Nat.sqrt Q), cell n a b Q M K f 1 d) +
      (∑ e ∈ Icc 2 (Nat.sqrt Q), cell n a b Q M K f e 1) +
      ∑ e ∈ Icc 2 (Nat.sqrt Q), ∑ d ∈ Icc 2 (Nat.sqrt Q), cell n a b Q M K f e d := by
  rw [restrict_table,sum_head (root_pos hq)]
  simp_rw [sum_head (root_pos hq)]
  rw [sum_add_distrib,cell,hf.one hq,one_mul]
  ring

#print axioms row_expansion
#print axioms restrict_table
#print axioms center_out

end ZwsAudit.Marked
end
