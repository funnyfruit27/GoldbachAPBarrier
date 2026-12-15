import ZwsCheckCubeBox

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {φ : ℝ → ℝ}

lemma diff_cont (hf : Continuous φ) (l : List ℝ) : Continuous (Wave.diff φ l) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    change Continuous (fun x => Wave.diff φ l x - Wave.diff φ l (x-a))
    exact ih.sub (ih.comp (continuous_id.sub continuous_const))

lemma diff_box (hf : Continuous φ) (l : List ℝ) (x : ℝ) :
    Wave.diff (box φ) l x = box (Wave.diff φ l) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    have h1 := diff_cont hf l
    have h2 (x : ℝ) : Continuous (fun y => Wave.diff φ l (x+y)) :=
      h1.comp (continuous_const.add continuous_id)
    rw [Wave.diff,ih,ih,box,box,box,← sub_div,← intervalIntegral.integral_sub
        ((h2 x).intervalIntegrable _ _) ((h2 (x-a)).intervalIntegrable _ _)]
    simp only [Wave.diff,sub_add_eq_add_sub]

def Smooth (k : ℕ) (φ : ℝ → ℝ) (C : ℝ) :=
  ∀ l : List ℝ, l.length ≤ k → (∀ x ∈ l, 0 ≤ x) → ∀ u, |Wave.diff φ l u| ≤ C * l.prod

lemma raise_order (hf : Continuous φ) (hC : 0 ≤ C) (hs : Smooth k φ C) :
    Smooth (k+1) (box φ) ((2/gap)*C) := by
  have hg : 1 ≤ 2 / gap := by norm_num [Shell.gap]
  intro l hl hh x
  cases l with
  | nil =>
    rw [Wave.diff,List.prod_nil,mul_one]
    have h0 (s : ℝ) : |φ s| ≤ C := by
      simpa [Wave.diff] using hs [] (by simp) (by simp) s
    exact (box_max h0 x).trans (le_mul_of_one_le_left hC hg)
  | cons a l =>
    rw [List.length_cons] at hl
    have ha := hh _ List.mem_cons_self
    have h := hs l (by omega) (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    rw [Wave.diff,diff_box hf,diff_box hf,List.prod_cons]
    exact (box_edge (diff_cont hf l) h ha x).trans_eq (by ring)

#print axioms diff_box
#print axioms raise_order

end ZwsAudit.Cube
end
