import ZwsCheckQuintEight
import ZwsCheckQuintTiny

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

lemma seven_nonpos (hm : 1 < m) (hr : m.primeFactors.card = 7) : pulse5 m ≤ 0 := by
  have hv := wave_le hm
  have hr' : (Wave.lengths m m).length = 7 := by rwa [Rise.length_eq]
  rw [via_wave (by omega : m ≠ 0)]
  have hh := Wave.lengths_nonneg (m:=m) (N:=m)
  refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (log_nn _)) ?_
  generalize Wave.lengths m m = l at hh hv hr' ⊢
  cases l with
  | nil => simp at hr'
  | cons a r =>
    have ha := hh _ List.mem_cons_self
    have hd : Dome r.sum (Wave.diff quintic r) :=
      general_dome 4 (by rw [List.length_cons] at hr';omega)
        (fun _ hu => hh _ (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons] at hv
    exact sub_nonpos.mpr (inward hd (sub_le_self (1/2) ha) (by linarith))

def inside (m : ℕ) : Prop := ∀ q ∈ m.primeFactors, q^2 < m
def wide (m : ℕ) : Prop := 7 ≤ m.primeFactors.card ∧ inside m
def negativeBand (m : ℕ) : Prop :=
  wide m ∧ (m.primeFactors.card = 7 ∨ Squarefree m ∧ factors m = 8)
def undecided (m : ℕ) : Prop :=
  inside m ∧ 8 ≤ m.primeFactors.card ∧ (Squarefree m → Even (factors m) ∧ 10 ≤ factors m)

lemma rank_card (hs : Squarefree m) : factors m = m.primeFactors.card :=
  (Center.rank_eq m hs).symm.trans (Rise.length_eq m m)

lemma short_positive (hm : 1 < m) (hr : m.primeFactors.card ≤ 6) :
    0 ≤ splitScore m := by
  by_cases hp : m.Prime
  · rw [splitScore,ite_eq_left hp]
  have hh := split_exact hm
  rw [ZwsAudit.theta,ite_eq_right hp,zero_add] at hh
  rw [← hh]
  exact six_nn (by omega) (by rwa [Rise.length_eq])

lemma long_eq (hm : 1 < m) (hr : 7 ≤ m.primeFactors.card) :
    splitScore m = pulse5 m := by
  have hp : ¬m.Prime := fun hp => by
    rw [← Rise.length_eq m m,Wave.lengths_prime hp] at hr
    simp at hr
  have hh := split_exact hm
  rwa [ZwsAudit.theta,ite_eq_right hp,zero_add,eq_comm] at hh

lemma is_nonpos (hm : 1 < m) (h : negativeBand m) : splitScore m ≤ 0 := by
  rw [long_eq hm h.1.1]
  rcases h.2 with h7|⟨hs,h8⟩
  · exact seven_nonpos hm h7
  exact eight_nonpos hm hs h8

#print axioms seven_nonpos
#print axioms short_positive
#print axioms is_nonpos

end ZwsAudit.Quint
end
