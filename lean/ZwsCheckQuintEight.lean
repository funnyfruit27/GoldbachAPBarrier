import ZwsCheckQuintDome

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

lemma second_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    Wave.diff (bend 1) [a,b] x = max 0 (min (min a b) (min x (a+b-x))) := by
  rw [Wave.diff,first_diff hb,first_diff hb]
  simp only [max_def,min_def]
  grind

lemma base_dome {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Dome ([a,b] : List ℝ).sum (Wave.diff (bend 1) [a,b]) := by
  simp only [List.sum_cons,List.sum_nil,add_zero]
  constructor
  · intro x
    rw [second_diff ha hb,second_diff ha hb,show a+b-(a+b-x)=x by ring,
      min_comm (a+b-x) x]
  intro x hx y hy hxy
  change (a+b)/2 ≤ x at hx
  rw [second_diff ha hb,second_diff ha hb,min_eq_right (by linarith : a+b-y ≤ y),
      min_eq_right (by linarith : a+b-x ≤ x)]
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma general_dome (k : ℕ) {l : List ℝ} (hl : l.length = k+2) (h : ∀ a ∈ l, 0 ≤ a) :
    Dome l.sum (Wave.diff (bend (k+1)) l) := by
  induction k generalizing l with
  | zero =>
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    exact base_dome (h _ (by simp)) (h _ (by simp))
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [List.length_cons] at hl
      exact lift_dome k (ih (by omega) (fun _ hx => h _ (List.mem_cons_of_mem a hx)))
        (h _ List.mem_cons_self)

lemma eight_aux {l : List ℝ} (hl : l.length = 8) (h : ∀ a ∈ l, 0 ≤ a) :
    Wave.diff quintic l (l.sum/2) ≤ 0 := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | a::b::r =>
    have ha := h _ List.mem_cons_self
    have hb := h b (by simp)
    have hd : Dome r.sum (Wave.diff quintic r) :=
      general_dome 4 (by simp only [List.length_cons] at hl;omega)
        (fun t ht => h _ (by simp [ht]))
    let x := (a+(b+r.sum))/2
    have h1 := inward hd (sub_le_self x hb) (by unfold x;linarith)
    have h2 := inward hd (sub_le_self x ha) (by unfold x;linarith)
    have hh : Wave.diff quintic r (x-a-b) = Wave.diff quintic r x := by
      rw [show x-a-b=r.sum-x by unfold x;ring,hd.1]
    rw [List.sum_cons,List.sum_cons,Wave.diff,Wave.diff,Wave.diff]
    change Wave.diff quintic r x - Wave.diff quintic r (x-b) -
      (Wave.diff quintic r (x-a) - Wave.diff quintic r (x-a-b)) ≤ 0
    linarith only [h1,h2,hh]

theorem eight_nonpos (hm : 1 < m) (hs : Squarefree m) (hr : factors m = 8) :
    pulse5 m ≤ 0 := by
  have hv : (Wave.lengths m m).sum = 1 := by
    rw [Center.sum_eq m hs,coordinate,div_self (log_pos (by exact_mod_cast hm : (1:ℝ) < m)).ne']
  have he := eight_aux (l:=Wave.lengths m m) (by rwa [rank_eq m hs]) Wave.lengths_nonneg
  rw [hv] at he
  rw [via_wave hs.ne_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (log_nn m)) he

#print axioms general_dome
#print axioms eight_aux
#print axioms eight_nonpos

end ZwsAudit.Quint
end
