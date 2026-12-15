import ZwsCheckQuintSeven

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

theorem necessary_support (hm : 1 < m) (hr : 7 ≤ m.primeFactors.card)
    (hv : splitScore m ≠ 0) :
    negativeBand m ∨ undecided m := by
  rw [long_eq hm hr] at hv
  have hi : inside m := by
    intro q hq
    exact lt_of_not_ge (fun h => hv (strip hm hr hq h))
  by_cases h7 : m.primeFactors.card = 7
  · exact Or.inl ⟨⟨hr,hi⟩,Or.inl h7⟩
  by_cases h8 : Squarefree m ∧ factors m = 8
  · exact Or.inl ⟨⟨hr,hi⟩,Or.inr h8⟩
  refine Or.inr ⟨hi,by omega,fun hs => ?_⟩
  have he : Even (factors m) := by
    by_contra h
    exact hv (skip_odd hm hs (Nat.not_even_iff_odd.mp h) (by rwa [Quint.rank_card hs]))
  refine ⟨he,?_⟩
  have h := Quint.rank_card hs
  have h9 : factors m ≠ 8 := fun e => h8 ⟨hs,e⟩
  obtain ⟨k,hk⟩ := he
  omega

def low (m : ℕ) := if m.primeFactors.card ≤ 6 then splitScore m else 0
def credit (m : ℕ) := if negativeBand m then -splitScore m else 0
def high (m : ℕ) := if undecided m then splitScore m else 0

lemma low_nn (hm : 1 < m) : 0 ≤ low m := by
  rw [low]
  split
  · exact short_positive hm (by assumption)
  exact le_rfl

lemma credit_nn (hm : 1 < m) : 0 ≤ credit m := by
  rw [credit]
  split
  · exact neg_nonneg.mpr (is_nonpos hm (by assumption))
  exact le_rfl

lemma separate (h : negativeBand m) : ¬undecided m := by
  intro hu
  rcases h.2 with h7|⟨hs,h8⟩
  · have := hu.2.1;omega
  have := (hu.2.2 hs).2
  omega

theorem cut (hm : 1 < m) : splitScore m = low m + high m - credit m := by
  rw [low,high,credit]
  by_cases hz : splitScore m = 0
  · simp [hz]
  by_cases h : m.primeFactors.card ≤ 6
  · have hh : ¬negativeBand m := fun a => by have := a.1.1;omega
    have h' : ¬undecided m := fun a => by have := a.2.1;omega
    simp [h,hh,h']
  rcases necessary_support hm (by omega) hz with h1|h1
  · simp [h,h1,separate h1]
  have hh : ¬negativeBand m := fun a => separate a h1
  simp [h,h1,hh]

#print axioms necessary_support
#print axioms low_nn
#print axioms credit_nn
#print axioms cut

end ZwsAudit.Quint
end
