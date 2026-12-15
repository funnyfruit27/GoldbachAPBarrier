import ZwsCheckCenterMean

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def polynomial (x : ℝ) := x^3

lemma reflection (l : List ℝ) (x : ℝ) :
    Wave.diff polynomial l x =
      Wave.diff cube l x - (-1:ℝ)^l.length * Wave.diff cube l (l.sum-x) := by
  induction l generalizing x with
  | nil =>
    simp only [Wave.diff,polynomial,cube,List.length_nil,List.sum_nil,pow_zero,one_mul,zero_sub]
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

lemma odd_identity {l : List ℝ} (h : Odd l.length) :
    Wave.diff polynomial l (l.sum/2) = 2 * Wave.diff cube l (l.sum/2) := by
  rw [reflection,h.neg_one_pow,show l.sum-l.sum/2=l.sum/2 by ring]
  ring

lemma third (a b c x : ℝ) :
    Wave.diff polynomial [a,b,c] x = 6*a*b*c := by
  simp only [Wave.diff,polynomial]
  ring

lemma vanish {l : List ℝ} (h : 4 ≤ l.length) (x : ℝ) :
    Wave.diff polynomial l x = 0 := by
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
    rw [Wave.diff]
    by_cases hh : 4 ≤ l.length
    · rw [ih hh,ih hh,sub_zero]
    have h3 : l.length = 3 := by rw [List.length_cons] at h;omega
    obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp h3
    rw [third,third,sub_self]

theorem odd_zero {l : List ℝ} (hh : Odd l.length) (h : 4 ≤ l.length) :
    Wave.diff cube l (l.sum/2) = 0 := by
  linarith only [odd_identity hh,vanish h (l.sum/2)]

theorem triple {l : List ℝ} (h : l.length = 3) :
    Wave.diff cube l (l.sum/2) = 3 * l.prod := by
  have hh := odd_identity (l:=l) (by rw [h];decide)
  obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp h
  rw [third] at hh
  simp only [List.prod_cons,List.prod_nil]
  linarith only [hh]

#print axioms reflection
#print axioms odd_zero
#print axioms triple

end ZwsAudit.Center
end
