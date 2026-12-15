import ZwsCheckCenterParity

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

def factors (m : ℕ) := m.primeFactorsList.length
def tripleWeight (n m : ℕ) := 3 * ∏ p ∈ m.primeFactors, coordinate n p

lemma rank_eq (n : ℕ) (hs : Squarefree m) : (Wave.lengths n m).length = factors m := by
  rw [Wave.lengths,List.length_map,factors]
  exact List.nodup_iff_length_dedup_eq.mp
    ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)

lemma factor_perm (n m : ℕ) :
    (Wave.lengths n m).Perm (m.primeFactors.toList.map (coordinate n)) := by
  simpa using Cube.permute (Subset.refl m.primeFactors) n

lemma sum_eq (n : ℕ) (hs : Squarefree m) :
    (Wave.lengths n m).sum = coordinate n m := by
  rw [(factor_perm n m).sum_eq,Finset.sum_map_toList]
  have h := Screened.log_prod n (U:=m.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  change coordinate n (∏ p ∈ m.primeFactors, p) = ∑ p ∈ m.primeFactors, coordinate n p at h
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  exact h.symm

lemma pulse_eq (n : ℕ) (hs : Squarefree m) :
    pulse n m = Wave.diff cube (Wave.lengths n m) ((Wave.lengths n m).sum/2) := by
  rw [sum_eq n hs,Wave.diff_moebius _ n hs.ne_zero]
  rfl

theorem drop_odd (n : ℕ) (hs : Squarefree m) (ho : Odd (factors m)) (h : 5 ≤ factors m) :
    pulse n m = 0 := by
  rw [pulse_eq n hs]
  exact odd_zero (by rwa [rank_eq n hs]) (by rw [rank_eq n hs];omega)

theorem third_eq (n : ℕ) (hs : Squarefree m) (h : factors m = 3) :
    pulse n m = tripleWeight n m := by
  rw [pulse_eq n hs,triple (by rw [rank_eq n hs,h]),(factor_perm n m).prod_eq,
    Finset.prod_map_toList]
  rfl

theorem prime_eq (n : ℕ) (hp : m.Prime) :
    pulse n m = coordinate n m ^3 / 8 := by
  rw [pulse_eq n hp.squarefree,Wave.lengths_prime hp]
  have h := Cube.x_nn n m
  change 0 ≤ Wave.len n m at h
  change Wave.diff cube [Wave.len n m] ([Wave.len n m].sum/2) = Wave.len n m ^ 3 / 8
  simp only [List.sum_cons,List.sum_nil,add_zero,Wave.diff,cube]
  rw [max_eq_right (by linarith),max_eq_left (by linarith)]
  ring

#print axioms rank_eq
#print axioms sum_eq
#print axioms drop_odd
#print axioms third_eq
#print axioms prime_eq

end ZwsAudit.Center
end
