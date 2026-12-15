import ZwsCheckGateTotal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem mem_panel (ev : Even n) :
    m ∈ panel n ↔ 3*n < 8*m ∧ 2*m < n ∧ Squarefree m ∧
    (∀ p ∈ m.primeFactorsList, (n:ℝ)^(1/6:ℝ) ≤ p) ∧
    (m.primeFactorsList.length = 2 ∨ m.primeFactorsList.length = 3) := by
  obtain ⟨x,rfl⟩ := even_iff_two_dvd.mp ev
  rw [panel,population,population,show 2*x/2=x by omega]
  unfold Slice.layer
  rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter,← and_or_left,
    Slice.full,Grid.zone,Finset.mem_filter,Finset.mem_Icc]
  unfold Grid.domain Grid.rank
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,_,h,hs,hf⟩,hc⟩
    exact ⟨by omega,h,hs,hf,hc⟩
  · rintro ⟨hl,h,hs,hf,hc⟩
    exact ⟨⟨⟨by omega,by omega⟩,by omega,h,hs,hf⟩,hc⟩

theorem genuine_spec (h : m ∈ genuine n) :
    3*n ≤ 8*m ∧ 2*m < n ∧ m.Prime ∧ (n-m).Prime := by
  obtain ⟨hs,hp⟩ := mem_filter.mp h
  obtain ⟨_,h2,h3,_,hq,_⟩ := pool_info (mem_filter.mp hs).1
  exact ⟨h3,h2,hp,hq⟩

/-- An inequality valid without any hypothesis on the size of the true prime-pair term. -/
theorem tradeoff (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      33/100 * bench n < amount n (genuine n) + drift n := by
  filter_upwards [saved_lower hg hs,model_upper,eventually_ge_atTop 16] with n hl hu hn ev
  have h := (hl ev).1
  rw [split_saved,split_joint] at h
  have hm : observed n 2 + observed n 3 ≤
      amount n (population n 1) + amount n (population n 2) :=
    add_le_add (population_floor hn ev 1) (population_floor hn ev 2)
  rw [drift_eq,total_amount]
  linarith only [h,hu ev,hm]

theorem price_paid (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → drift n ≤ 329/1000 * bench n →
      1/1000 * bench n < ((genuine n).card:ℝ)*log n^2 ∧ threshold n < centralMass n := by
  filter_upwards [tradeoff hg hs,eventually_ge_atTop 72,logNatTop.eventually_ge_atTop 10]
    with n h hn hl ev ha
  have hi : 1/1000 * bench n < amount n (genuine n) := by linarith only [h ev,ha]
  exact ⟨hi.trans_le (amount_upper n _),lt_of_not_ge fun hc =>
    hi.not_ge (genuine_bound hn ev hl hc)⟩

def Remaining : Prop := ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
  drift n ≤ 329/1000 * bench n

theorem to_original (hg : Global) (hs : Supply) (h : Remaining) : Sieve.Original := by
  apply Sieve.goal_of_escape
  filter_upwards [price_paid hg hs,h] with n hp hd ev hl
  exact (hp ev (hd ev hl)).2

#print axioms mem_panel
#print axioms genuine_spec
#print axioms tradeoff
#print axioms price_paid
#print axioms to_original

end ZwsAudit.Gate
end
