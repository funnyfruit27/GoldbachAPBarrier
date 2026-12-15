import ZwsCheckQuintBend

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma first_diff {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    Wave.diff (bend 1) [a] x = min a (max 0 x) := by
  simp only [Wave.diff,bend,pow_one]
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,max_eq_left (by linarith : x-a ≤ 0),min_eq_right ha,sub_zero]
  rw [max_eq_right h]
  rcases le_total x a with h'|h'
  · rw [max_eq_left (by linarith : x-a ≤ 0),min_eq_right h',sub_zero]
  rw [max_eq_right (by linarith : 0 ≤ x-a),min_eq_left h']
  ring

lemma first_nn {l : List ℝ} (hl : l.length ≤ 2) (hn : ∀ a ∈ l, 0 ≤ a) (x : ℝ) :
    0 ≤ Wave.diff (bend 1) l x := by
  match l with
  | [] => simp [Wave.diff,bend]
  | [a] =>
    rw [first_diff (hn a (by simp))]
    exact le_min (hn _ (by simp)) (le_max_left ..)
  | a::b::l =>
    have he : l = [] := by simpa using hl
    subst l
    have ha := hn a (by simp)
    have hb := hn b (by simp)
    rw [Wave.diff,first_diff hb,first_diff hb]
    exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (sub_le_self _ ha)))

lemma short_nn (k : ℕ) {l : List ℝ} (hl : l.length ≤ k+2) (hn : ∀ a ∈ l, 0 ≤ a)
    (x : ℝ) : 0 ≤ Wave.diff (bend (k+1)) l x := by
  induction k generalizing l x with
  | zero => exact first_nn hl hn x
  | succ k ih =>
    cases l with
    | nil => exact pow_nonneg (le_max_left ..) _
    | cons a l =>
      have h1 := hn _ List.mem_cons_self
      rw [List.length_cons] at hl
      have hm : Monotone (Wave.diff (bend (k+2)) l) :=
        monotone_of_hasDerivAt_nonneg (bend_diff k l)
          (fun y => mul_nonneg (by positivity)
            (ih (by omega) (fun u hu => hn _ (List.mem_cons_of_mem a hu)) y))
      exact sub_nonneg.mpr (hm (sub_le_self x h1))

theorem six_nn (hm : m ≠ 0) (hr : (Wave.lengths m m).length ≤ 6) :
    0 ≤ pulse5 m := by
  rw [via_wave hm]
  exact mul_nonneg (mul_nonneg (by norm_num) (log_nn _))
    (short_nn 4 hr Wave.lengths_nonneg _)

#print axioms first_diff
#print axioms short_nn
#print axioms six_nn

end ZwsAudit.Quint
end
