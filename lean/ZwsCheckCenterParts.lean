import ZwsCheckCenterThin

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

def primary (n m : ℕ) := if m.Prime then coordinate n m^3 / 8 else 0

def selected (T : ℝ) (n m : ℕ) : Prop :=
  clean n T m ∧ Squarefree m ∧ 2 ≤ factors m

def triples (T : ℝ) (n m : ℕ) :=
  if selected T n m ∧ factors m = 3 then tripleWeight n m else 0

def evenPart (T : ℝ) (n m : ℕ) :=
  if selected T n m ∧ Even (factors m) then pulse n m else 0

def reduced (T : ℝ) (n m : ℕ) := primary n m + triples T n m + evenPart T n m

lemma prime_part (n : ℕ) (T : ℝ) (hp : m.Prime) :
    reduced T n m = pulse n m := by
  have h : ¬selected T n m := fun h => by
    simpa [factors,Nat.primeFactorsList_prime hp] using h.2.2
  simp only [reduced,primary,triples,evenPart,h,false_and,hp,ite_false,ite_true,add_zero,prime_eq n hp]

lemma picked (h : selected T n m) : reduced T n m = pulse n m := by
  have h1 := h.2.2
  have hp : ¬m.Prime := fun hp => by simp [factors,Nat.primeFactorsList_prime hp] at h1
  rw [reduced,primary,ite_eq_right hp,zero_add,triples,evenPart]
  by_cases h3 : factors m = 3
  · have ho : ¬Even (factors m) := by rw [h3];decide
    rw [ite_eq_left (And.intro h h3),ite_eq_right (fun hh => ho hh.2),add_zero,third_eq n h.2.1 h3]
  rw [ite_eq_right (fun hh => h3 hh.2),zero_add]
  by_cases he : Even (factors m)
  · exact ite_eq_left ⟨h,he⟩
  have ho := Nat.not_even_iff_odd.mp he
  have h5 : 5 ≤ factors m := by obtain ⟨k,hk⟩ := ho;omega
  rw [ite_eq_right (fun hh => he hh.2),drop_odd n h.2.1 ho h5]

lemma outside (T : ℝ) (n m : ℕ) (hp : ¬m.Prime) (h : ¬selected T n m) :
    reduced T n m = 0 := by simp [reduced,primary,triples,evenPart,hp,h]

lemma point (T : ℝ) (n m : ℕ) :
    |pulse n m - reduced T n m| ≤ |pulse n m| := by
  by_cases hp : m.Prime
  · simpa only [prime_part n T hp,sub_self,abs_zero] using abs_nonneg (pulse n m)
  by_cases h : selected T n m
  · simpa only [picked h,sub_self,abs_zero] using abs_nonneg (pulse n m)
  rw [outside T n m hp h,sub_zero]

lemma exact_point (hm : 1 < m) (h : clean n T m) (hs : Squarefree m) :
    reduced T n m = pulse n m := by
  by_cases hp : m.Prime
  · exact prime_part n T hp
  exact picked ⟨h,hs,Screened.at_least_two hm hp⟩

lemma ranks (hn : 1 < n) (ht : 0 < T) (hm : m ≤ n) (h : selected T n m) :
    factors m ≤ ⌊1/T⌋₊ := by
  rw [factors]
  simpa only [ArithmeticFunction.cardFactors_apply] using
    clean_bound (Nat.pos_of_ne_zero h.2.1.ne_zero) hm hn ht h.1

#print axioms prime_part
#print axioms picked
#print axioms point
#print axioms exact_point
#print axioms ranks

end ZwsAudit.Center
end
