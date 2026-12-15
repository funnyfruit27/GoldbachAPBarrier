import ZwsCheckCenterRank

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

theorem count_dvd (hu : ∀ p ∈ U, p < n) (d : ℕ) :
    (((U).filter (fun p => d ∣ n-p)).card:ℝ) ≤ (n:ℝ) / d := by
  have hs : ((U).filter (fun p => d ∣ n-p)).card ≤
      ((range n).filter (fun p => d ∣ p+1)).card := by
    refine card_le_card_of_injOn (fun p => n-p-1) ?_ ?_
    · intro p hp
      obtain ⟨he,hc⟩ := mem_filter.mp hp
      have := Nat.sub_pos_of_lt (hu _ he)
      change n-p-1 ∈ (range n).filter (fun p => d ∣ p+1)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel this]⟩
    · intro p hp q hq he
      have h1 := Nat.sub_pos_of_lt (hu _ (mem_filter.mp hp).1)
      have h2 := Nat.sub_pos_of_lt (hu _ (mem_filter.mp hq).1)
      change n-p-1 = n-q-1 at he
      omega
  rw [Nat.card_multiples] at hs
  refine (Nat.cast_le.mpr hs).trans ?_
  by_cases hd : d = 0
  · simp [hd]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < d)]
  exact_mod_cast Nat.div_mul_le_self n d

theorem count_square (hs : ∀ p ∈ U, p < n)
    (hu : 1 ≤ u) (hn : u ≤ n) (hr : ∀ p ∈ U, u < (n-p).minFac ∧ ¬Squarefree (n-p)) :
    (U.card:ℝ) ≤ (n:ℝ)/u := by
  let D (d : ℕ) := (U).filter fun p => (d+1)^2 ∣ n-p
  have hs' : U ⊆ (Ico u n).biUnion D := by
    intro p hp
    obtain ⟨h1,h2⟩ := hr p hp
    rw [Nat.squarefree_iff_prime_squarefree] at h2
    push Not at h2
    obtain ⟨q,hq,hd⟩ := h2
    have hqm := dvd_of_mul_left_dvd hd
    have h3 := Nat.minFac_le_of_dvd hq.two_le hqm
    have h4 := Nat.le_of_dvd (Nat.sub_pos_of_lt (hs p hp)) hqm
    have hq1 := hq.one_lt
    refine mem_biUnion.mpr ⟨q-1,mem_Ico.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨hp,?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q),pow_two]
    exact hd
  refine le_trans ?_ (squares_tail hu hn)
  have hcard := (card_le_card hs').trans card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun d _ => ?_
  have h := count_dvd hs ((d+1)^2)
  push_cast at h
  exact h


#print axioms count_dvd
#print axioms count_square

end ZwsAudit.Center
end
