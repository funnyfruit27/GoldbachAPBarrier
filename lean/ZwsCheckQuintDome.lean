import ZwsCheckQuintDominant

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

def Dome (z : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, f (z-x) = f x) ∧ AntitoneOn f (Set.Ici (z/2))

variable {F₀ F₁ : ℝ → ℝ}

lemma inward (h : Dome Z F₀) (hx : α ≤ β) (hs : Z ≤ α+β) : F₀ β ≤ F₀ α := by
  rcases le_total (Z/2) α with h1|h1
  · exact h.2 h1 (h1.trans hx) hx
  rw [← h.1 α]
  exact h.2 (show Z/2 ≤ Z-α by linarith) (show Z/2 ≤ β by linarith) (by linarith)

lemma turning (hd : ∀ x, HasDerivAt F₀ (F₁ x) x)
    (he : ∀ x, F₁ (Z-x) = -F₁ x) (hs : ∀ x : ℝ, Z/2 ≤ x → F₁ x ≤ 0) :
    Dome Z F₀ := by
  constructor
  · have hv : ∀ x, HasDerivAt (fun t => F₀ (Z-t)-F₀ t) ((0 : ℝ → ℝ) x) x := by
      intro x
      have h := (HasDerivAt.comp_const_sub Z x (hd _)).sub (hd x)
      rw [he,neg_neg,sub_self] at h
      exact h
    have h1 := monotone_of_hasDerivAt_nonneg hv le_rfl
    have h2 := antitone_of_hasDerivAt_nonpos hv le_rfl
    intro x
    have heq (s t : ℝ) (h : s ≤ t) : F₀ (Z-s)-F₀ s = F₀ (Z-t)-F₀ t :=
      le_antisymm (h1 h) (h2 h)
    have he' : F₀ (Z-x)-F₀ x = F₀ (Z-Z/2)-F₀ (Z/2) := by
      rcases le_total x (Z/2) with h|h
      · exact heq _ _ h
      exact (heq _ _ h).symm
    rwa [show Z-Z/2=Z/2 by ring,sub_self,sub_eq_zero] at he'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=F₁) (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hs _ (interior_subset hx))

lemma lift_dome (k : ℕ) {l : List ℝ} (h : Dome l.sum (Wave.diff (bend (k+1)) l))
    (ha : 0 ≤ α) : Dome (α::l).sum (Wave.diff (bend (k+2)) (α::l)) := by
  refine turning (bend_diff k (α::l)) ?_ ?_
  · intro x
    rw [List.sum_cons,Wave.diff,Wave.diff,show α+l.sum-x=l.sum-(x-α) by ring,
      show l.sum-(x-α)-α=l.sum-x by ring,h.1,h.1]
    ring
  intro x hx
  rw [List.sum_cons] at hx
  rw [Wave.diff]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
    (inward h (sub_le_self _ ha) (by linarith)))

#print axioms inward
#print axioms turning
#print axioms lift_dome

end ZwsAudit.Quint
end
