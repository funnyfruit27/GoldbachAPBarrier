import ZwsCheckScreenedSum

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def block (n r c : ℕ) := (samples (n/2) (5*n/8)).filter
  (fun p => Risk n r (n-p) ∧ (largePrimes n (n-p)).card = c)
def sliceLoss (n c : ℕ) := ∑ r ∈ ambient n, log n *
  ∑ p ∈ block n r c, logWeight p * (-weight n r (n-p))

lemma risk_size (h : Risk n r m) : (largePrimes n m).card ∈ Icc 1 3 :=
  mem_Icc.mpr ⟨card_pos.mpr ⟨r,h.1⟩,h.2.2.2.1⟩

lemma block_disjoint (n r : ℕ) (h : i ≠ j) :
    Disjoint (block n r i) (block n r j) := by
  rw [Finset.disjoint_left]
  exact fun _ hi hj => h ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)

theorem split_loss (n : ℕ) : loss n = ∑ c ∈ Icc 1 3, sliceLoss n c := by
  rw [loss]
  simp only [sliceLoss]
  rw [sum_comm (s:=Icc 1 3)]
  refine sum_congr rfl fun r _ => ?_
  rw [whole,← mul_sum]
  congr 1
  simp only [block,sum_filter]
  rw [sum_comm (s:=Icc 1 3)]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : Risk n r (n-p)
  · simp [penalty,h,risk_size h]
  simp [h,penalty]

theorem some_slice (h : 63/1000 * bench n < loss n) :
    ∃ c ∈ Icc 1 3, 21/1000 * bench n < sliceLoss n c := by
  by_contra! hh
  have h1 := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,show (Icc 1 3 : Finset ℕ).card = 3 by decide] at h1
  rw [split_loss n] at h
  norm_num at h1
  linarith only [h1,h]

#print axioms block_disjoint
#print axioms split_loss
#print axioms some_slice

end ZwsAudit.Screened
end
