import ZwsCheckGateLoss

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

def price (i : ℕ) (_ : Fin i → ℝ) : ℝ := if i = 3 ∨ i = 4 then 1 else 0
def many (m : ℕ) : ℝ := if Grid.rank m = 4 ∨ Grid.rank m = 5 then 1 else 0

lemma packet_bound : 4 * packet (1/6) price + 1/1000 ≤ 609/2000 := by
  have he (d : ℕ) (hd : d ≠ 3) (ht : d ≠ 4) :
      weightedMass (plain (1/6)) (price d) = 0 := by
    simp [weightedMass,price,hd,ht]
  have h3 : weightedMass (plain (1/6)) (price 3) < 75/1000 := by
    rw [show price 3 = fun _ => (1:ℝ) by funext; simp [price]]
    exact four
  have h4 : weightedMass (plain (1/6)) (price 4) < 875/1000000 := by
    rw [show price 4 = fun _ => (1:ℝ) by funext; simp [price]]
    exact five
  have hg : grades (1/6) = Finset.range 6 := by norm_num [grades]
  rw [packet,hg]
  norm_num [sum_range_succ,he 0 (by decide) (by decide),he 1 (by decide) (by decide),
    he 2 (by decide) (by decide),he 5 (by decide) (by decide)]
  linarith only [h3,h4]

theorem many_cap (g₀ : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → value n (1/6) many ≤ 609/2000 * bench n := by
  have hc : ∀ i ∈ grades (1/6), Continuous (price i) := fun i _ => continuous_const
  have hf : ∀ i ∈ grades (1/6), ∀ u, 0 ≤ price i u := by
    intro i _ u
    unfold price
    split <;> norm_num
  filter_upwards [central_cap g₀ (by norm_num : (0:ℝ) < 1/6) (by norm_num)
    hc hf (by norm_num : (0:ℝ) < 1/1000),eventually_ge_atTop 72] with n h hn ev
  have hw : envelope n (1/6) many price := by
    intro i _ v _ h
    have ht := (layer_info (by omega : 4 ≤ n/2) h).2.2.2
    unfold price many
    rw [ht]
    split <;> split <;> first | norm_num; done | omega
  exact (h ev many hw).trans (mul_le_mul_of_nonneg_right packet_bound
    (Hinge.bench_pos (by omega) ev).le)

#print axioms packet_bound
#print axioms many_cap

end ZwsAudit.Gate
end
