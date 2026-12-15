import ZwsCheckQuintRanks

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

def squares (l : List ℝ) := (l.map (fun x => x^2)).sum

def three (m : ℕ) := 80 * log m * (Wave.lengths m m).prod * squares (Wave.lengths m m)
def five (m : ℕ) := 1920 * log m * (Wave.lengths m m).prod

theorem three_score (hm : 1 < m) (hs : Squarefree m) (hr : factors m = 3) :
    pulse5 m = three m := by
  rw [packed hm hs (by rw [hr];decide),three]
  have h : (Wave.lengths m m).length = 3 := by rw [rank_eq m hs,hr]
  obtain ⟨x,y,z,e⟩ := List.length_eq_three.mp h
  rw [e,fifth_aux]
  simp only [squares,List.sum_cons,List.sum_nil,List.prod_cons,List.prod_nil,
    List.map_cons,List.map_nil]
  ring

lemma triple_nn (m : ℕ) : 0 ≤ three m := by
  have h : 0 ≤ (Wave.lengths m m).prod := List.prod_nonneg Wave.lengths_nonneg
  have h2 : 0 ≤ squares (Wave.lengths m m) := by
    apply List.sum_nonneg
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact sq_nonneg _
  have h3 := log_nn m
  unfold three
  positivity

lemma five_nn (m : ℕ) : 0 ≤ five m := by
  have h : 0 ≤ (Wave.lengths m m).prod := List.prod_nonneg Wave.lengths_nonneg
  have h3 := log_nn m
  unfold five
  positivity

def splitScore (m : ℕ) :=
  if m.Prime then 0
  else if Squarefree m ∧ Odd (factors m) then
    if factors m = 3 then three m else if factors m = 5 then five m else 0
  else pulse5 m

theorem split_exact (hm : 1 < m) :
    pulse5 m = ZwsAudit.theta m + splitScore m := by
  by_cases hp : m.Prime
  · rw [on_prime hp,splitScore,ZwsAudit.theta,ite_eq_left hp,ite_eq_left hp,add_zero]
  rw [splitScore,ZwsAudit.theta,ite_eq_right hp,ite_eq_right hp,zero_add]
  split
  · rename_i hs
    split
    · rename_i h
      exact three_score hm hs.1 h
    split
    · rename_i h
      exact five_score hm hs.1 h
    have h2 : 2 ≤ factors m := Screened.at_least_two hm hp
    obtain ⟨j,hj⟩ := hs.2
    exact skip_odd hm hs.1 ⟨j,hj⟩ (by omega)
  rfl

#print axioms three_score
#print axioms triple_nn
#print axioms five_nn
#print axioms split_exact

end ZwsAudit.Quint
end
