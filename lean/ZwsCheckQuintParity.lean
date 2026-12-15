import ZwsCheckQuintModel

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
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

def quintic (x : ℝ) := max 0 x ^ 5

def poly5 (x : ℝ) := x^5

lemma reflect5 (l : List ℝ) (x : ℝ) :
    Wave.diff poly5 l x =
      Wave.diff quintic l x - (-1:ℝ)^l.length * Wave.diff quintic l (l.sum-x) := by
  induction l generalizing x with
  | nil =>
    simp only [Wave.diff,poly5,quintic,List.length_nil,List.sum_nil,pow_zero,one_mul,zero_sub]
    rcases le_total 0 x with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
      ring
    rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
    ring
  | cons a l ih =>
    rw [Wave.diff,ih,ih,Wave.diff,Wave.diff,List.sum_cons,List.length_cons,pow_succ,
        show l.sum-(x-a) = a+l.sum-x by ring,
        show a+l.sum-x-a = l.sum-x by ring]
    ring

lemma odd5 {l : List ℝ} (h : Odd l.length) :
    Wave.diff poly5 l (l.sum/2) = 2 * Wave.diff quintic l (l.sum/2) := by
  rw [reflect5,h.neg_one_pow,show l.sum-l.sum/2=l.sum/2 by ring]
  ring

lemma fifth_aux (a b c x : ℝ) :
    Wave.diff poly5 [a,b,c] x =
      5*a*b*c*(3*(2*x-a-b-c)^2 + a^2+b^2+c^2) := by
  simp only [Wave.diff,poly5]
  ring

lemma fourth_aux (a b c d x : ℝ) :
    Wave.diff poly5 [a,b,c,d] x = 60*a*b*c*d*(2*x-a-b-c-d) := by
  rw [Wave.diff,fifth_aux,fifth_aux]
  ring

lemma fifth (a b c d e x : ℝ) :
    Wave.diff poly5 [a,b,c,d,e] x = 120*a*b*c*d*e := by
  rw [Wave.diff,fourth_aux,fourth_aux]
  ring

lemma five_case {l : List ℝ} (hl : l.length = 5) (x : ℝ) :
    Wave.diff poly5 l x = 120 * l.prod := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | a::b::l =>
    have h3 : l.length = 3 := by simp only [List.length_cons] at hl;omega
    obtain ⟨c,d,e,rfl⟩ := List.length_eq_three.mp h3
    rw [fifth]
    simp only [List.prod_cons,List.prod_nil]
    ring

lemma annihilation {l : List ℝ} (h : 6 ≤ l.length) (x : ℝ) :
    Wave.diff poly5 l x = 0 := by
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
    rw [Wave.diff]
    by_cases hh : 6 ≤ l.length
    · rw [ih hh,ih hh,sub_zero]
    have h5 : l.length = 5 := by rw [List.length_cons] at h;omega
    rw [five_case h5,five_case h5,sub_self]

#print axioms odd5
#print axioms fifth
#print axioms annihilation

end ZwsAudit.Quint
end
