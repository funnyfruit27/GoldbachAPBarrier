import ZwsCheckScreenedUniform
import ZwsCheckScreenedPrime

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

def taper (n : ℕ) (t : ℝ) := Hinge.average n (right-t) - Hinge.average n (left-t)

def box (u v t : ℝ) : ℝ := if u < t ∧ t ≤ v then 1 else 0

def tiny : ℝ := width / 10000

lemma tiny_pos : 0 < tiny := div_pos width_pos (by norm_num)

lemma negative_average {t : ℝ} (hn : 2 ≤ n) (ht : t < 0) : Hinge.average n t = 0 := by
  have h1 : (n:ℝ)^t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) ht
  have h2 := Nat.floor_eq_zero.mpr h1
  simp [Hinge.average,h2]

lemma box_nonneg (u v t : ℝ) : 0 ≤ box u v t := by unfold box;split <;> norm_num

lemma envelope_all (hg : Global) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ t : ℝ, |Hinge.average n t| ≤ C*sigma n := by
  obtain ⟨K,hK,h⟩ := envelope hg
  refine ⟨K,hK,fun n hn ev t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · rw [negative_average hn ht,abs_zero]
    exact mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans (sigma_ge hn ev))
  exact h n hn ev t ht

lemma plateau {t : ℝ} (ha : ∀ z : ℝ, δ ≤ z →
    |Hinge.average n z - sigma n| ≤ tiny*sigma n) (ht : t ≤ left-δ) :
    taper n t ≤ sigma n * (2*tiny) := by
  have h1 := (abs_le.mp (ha (left-t) (by linarith))).1
  have h2 := (abs_le.mp (ha (right-t) (by linarith only [ht,show left ≤ right by norm_num [left,right]]))).2
  unfold taper
  linarith only [h1,h2]

lemma taper_majorant (hn : 2 ≤ n) (ev : Even n) (ha : ∀ z : ℝ, δ ≤ z →
    |Hinge.average n z - sigma n| ≤ tiny*sigma n) (hc : 1 ≤ C)
    (hC : ∀ z : ℝ, |Hinge.average n z| ≤ C*sigma n) (t : ℝ) :
    taper n t ≤ sigma n * (2*tiny + box left right t +
      2*C * box (left-δ) left t + 2*C * box (right-δ) right t) := by
  have hs := zero_le_one.trans (sigma_ge hn ev)
  have hc0 := zero_le_one.trans hc
  have h1 := box_nonneg left right t
  have h2 := box_nonneg (left-δ) left t
  have h3 := box_nonneg (right-δ) right t
  have hb : taper n t ≤ sigma n * (2*C) := by
    unfold taper
    linarith only [(abs_le.mp (hC (right-t))).2,(abs_le.mp (hC (left-t))).1]
  have hz := tiny_pos
  rcases le_or_gt t (left-δ) with ht|ht
  · exact (plateau ha ht).trans (mul_le_mul_of_nonneg_left (by
      linarith only [h1,mul_nonneg hc0 h2,mul_nonneg hc0 h3]) hs)
  rcases le_or_gt t left with he|he
  · rw [show box (left-δ) left t = 1 from ite_eq_left ⟨ht,he⟩]
    exact hb.trans (mul_le_mul_of_nonneg_left (by
      linarith only [hz,h1,mul_nonneg hc0 h3]) hs)
  have h0 := negative_average hn (sub_neg.mpr he)
  rcases le_or_gt t right with hu|hu
  · rcases le_or_gt t (right-δ) with h4|h4
    · rw [show box left right t = 1 from ite_eq_left ⟨he,hu⟩,taper,h0,sub_zero]
      have hi := (abs_le.mp (ha (right-t) (by linarith only [h4]))).2
      exact (show Hinge.average n (right-t) ≤ sigma n*(1+tiny) by linarith only [hi]).trans
        (mul_le_mul_of_nonneg_left (by
          linarith only [hz,mul_nonneg hc0 h2,mul_nonneg hc0 h3]) hs)
    rw [show box (right-δ) right t = 1 from ite_eq_left ⟨h4,hu⟩]
    exact hb.trans (mul_le_mul_of_nonneg_left (by
      linarith only [hz,h1,mul_nonneg hc0 h2]) hs)
  rw [taper,h0,negative_average hn (sub_neg.mpr hu),sub_zero]
  positivity

#print axioms negative_average
#print axioms envelope_all
#print axioms plateau
#print axioms taper_majorant

end ZwsAudit.Screened
end
