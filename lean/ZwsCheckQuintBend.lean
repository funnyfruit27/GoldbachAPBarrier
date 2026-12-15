import ZwsCheckQuintOdd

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

def bend (k : ℕ) (x : ℝ) := max 0 x ^ k

lemma bend_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (bend (j+2)) ((j+2:ℝ) * bend (j+1) x) x := by
  have left (h : x ≤ 0) :
      HasDerivWithinAt (bend (j+2)) ((j+2:ℝ) * bend (j+1) x) (Set.Iic 0) x := by
    have hz : (j+2:ℝ) * bend (j+1) x = 0 := by simp [bend,max_eq_left h]
    rw [hz]
    apply ((hasDerivAt_const x (0:ℝ)).hasDerivWithinAt).congr_of_mem _ h
    intro y hy
    simp [bend,max_eq_left (show y ≤ 0 from hy)]
  have right (h : 0 ≤ x) :
      HasDerivWithinAt (bend (j+2)) ((j+2:ℝ) * bend (j+1) x) (Set.Ici 0) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ (j+2)) ((j+2:ℝ) * bend (j+1) x) x := by
      convert (hasDerivAt_id' x).pow (j+2) using 1
      simp [bend,max_eq_right h]
    refine hp.hasDerivWithinAt.congr_of_mem ?_ h
    intro y hy
    exact congrArg (· ^ (j+2)) (max_eq_right (show 0 ≤ y from hy))
  rcases lt_trichotomy x 0 with h|h|h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · have h0 := (left h.le).union (right h.ge)
    rwa [Set.Iic_union_Ici,hasDerivWithinAt_univ] at h0
  exact (right h.le).hasDerivAt (Ici_mem_nhds h)

lemma bend_diff (j : ℕ) (l : List ℝ) (x : ℝ) :
    HasDerivAt (Wave.diff (bend (j+2)) l) ((j+2:ℝ) * Wave.diff (bend (j+1)) l x) x := by
  induction l generalizing x with
  | nil => exact bend_deriv j x
  | cons a l ih =>
    change HasDerivAt (fun y => Wave.diff (bend (j+2)) l y - Wave.diff (bend (j+2)) l (y-a))
      ((j+2:ℝ) * (Wave.diff (bend (j+1)) l x - Wave.diff (bend (j+1)) l (x-a))) x
    rw [mul_sub]
    exact (ih x).sub (HasDerivAt.comp_sub_const x a (ih (x-a)))

#print axioms bend_deriv
#print axioms bend_diff

end ZwsAudit.Quint
end
