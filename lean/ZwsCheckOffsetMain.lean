import ZwsCheckOffsetLayer
import ZwsCheckOffsetSupport

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem layer_members (hm : m ∈ layerSet n U j) :
    ∃ r ∈ U, m ∈ extra n r := by
  have h := (mem_filter.mp hm).2
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  exact ⟨r,mem_filter.mp hr⟩

theorem layer_support :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ active n, ∀ j, ∀ m ∈ layerSet n U j,
      3*n < 8*m ∧ 2*m < n ∧ (∀ p : ℕ, p.Prime → p ∣ m → cap n < p) ∧
      ∃ r ∈ U, ∃ s : ℕ, m=r*s ∧ r<s ∧ ¬s.Prime ∧ s.minFac.Prime ∧
        cap n < s.minFac ∧ (s.minFac:ℝ) ≤ (n:ℝ)^(83/200:ℝ) := by
  filter_upwards [composite_support] with n h ev U hu j m hm
  obtain ⟨r,hr,hx⟩ := layer_members hm
  obtain ⟨h1,h2,h3,h4⟩ := h ev r (hu hr) m hx
  exact ⟨h1,h2,h3,r,hr,h4⟩

theorem layers (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → 329/1000 * bench n < Gate.drift n →
      (∃ j < 5, 1/30 * bench n < -signed n (layerSet n (active n) j)) ∧
      (∃ j < 5, 57/5000 * bench n < -signed n (layerSet n (alerts n) j)) := by
  filter_upwards [found hg,eventually_ge_atTop 2] with n h hn ev hd
  obtain ⟨h1,h2,_⟩ := h ev hd
  obtain ⟨j,hj,hj'⟩ := one_layer hn (Subset.refl (active n)) h1
  obtain ⟨k,hk,hk'⟩ := one_layer hn (show alerts n ⊆ active n from filter_subset _ _) h2
  exact ⟨⟨j,hj,by linarith only [hj']⟩,⟨k,hk,by linarith only [hk']⟩⟩

def Necessary (n : ℕ) : Prop :=
  1/6 * bench n < ∑ r ∈ active n, shortfall n r ∧
  57/1000 * bench n < ∑ r ∈ alerts n, shortfall n r ∧
  1/280 < Anchor.harmonic (alerts n) ∧
  1/280 * (n:ℝ)^(17/100:ℝ) < ((alerts n).card:ℝ) ∧
  (∃ j < 5, 1/30 * bench n < -signed n (layerSet n (active n) j)) ∧
  (∃ j < 5, 57/5000 * bench n < -signed n (layerSet n (alerts n) j))

theorem necessary_of_drift (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → 329/1000 * bench n < Gate.drift n → Necessary n := by
  filter_upwards [found hg,layers hg] with n h1 h2 ev hd
  obtain ⟨ha,hb,hc,hd'⟩ := h1 ev hd
  exact ⟨ha,hb,hc,hd',h2 ev hd⟩

theorem forced (hg : Global) (hs : Gate.Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n → Necessary n := by
  filter_upwards [necessary_of_drift hg,Gate.excess_forced hg hs] with n h1 h2 ev hc
  exact h1 ev (h2 ev hc).1

def Covered (n : ℕ) : Prop :=
  ∀ j < 5, -signed n (layerSet n (active n) j) ≤ 1/30 * bench n

theorem enough (hg : Global) (hs : Gate.Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → Covered n →
      1/1000 * bench n < ((Gate.genuine n).card:ℝ)*log n^2 ∧ threshold n < centralMass n := by
  filter_upwards [layers hg,Gate.price_paid hg hs] with n h1 h2 ev hc
  apply h2 ev
  by_contra! h
  obtain ⟨j,hj,hl⟩ := (h1 ev h).1
  exact hl.not_ge (hc j hj)

def Remaining : Prop := ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → Covered n

theorem to_original (hg : Global) (hs : Gate.Supply) (h : Offset.Remaining) : Sieve.Original := by
  apply Sieve.goal_of_escape
  filter_upwards [enough hg hs,h] with n hp hd ev hl
  exact (hp ev (hd ev hl)).2

#print axioms layer_support
#print axioms layers
#print axioms necessary_of_drift
#print axioms forced
#print axioms enough
#print axioms to_original

end ZwsAudit.Offset
end
