import ZwsCheckTwinsSplit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def slots (i : ℕ) := (i+3) * 2054

def fits (n i : ℕ) (A : Basket) : Prop :=
  ∀ V ∈ A, (modulus V)^(2^i) ≤ n^slots i

lemma bounded_product (hn : 1 ≤ n) (hU : U ⊆ Cap.primesTo (cut n i)) (hs : U.card ≤ s) :
    (modulus U) ^ (2^i) ≤ n^s := by
  have hx : modulus U ≤ (cut n i)^U.card := by
    unfold modulus
    rw [← prod_const]
    exact Finset.prod_le_prod fun q hq => (mem_Icc.mp (mem_filter.mp (hU hq)).1).2
  refine (Nat.pow_le_pow_left hx (2^i)).trans ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact (Nat.pow_le_pow_left (brackets n i).1 _).trans (Nat.pow_le_pow_right hn hs)

lemma terminal_fit (hn : 1 ≤ n) (ht : cut n (i+1) < 4) :
    fits n i (Cap.primesTo (cut n i)).powerset := by
  have hu : cut n i < 4*4 := Nat.sqrt_lt.mp ht
  intro V hV
  have hv := mem_powerset.mp hV
  refine bounded_product hn hv ?_
  have hx : V ⊆ Icc 2 (cut n i) := hv.trans (filter_subset _ _)
  refine (card_le_card hx).trans ?_
  rw [Nat.card_Icc,slots]
  omega

def slice (n i : ℕ) := later (cut n (i+1)) (cut n i)
def digit (n i : ℕ) := retain (slice n i) (depthAt i)

lemma digit_power (hn : 1 ≤ n) (hv : V ∈ digit n i) : (modulus V)^(2^i) ≤ n^depthAt i := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hv
  have hs : V ⊆ Cap.primesTo (cut n i) := fun _ h => (Finset.mem_sdiff.mp (mem_powerset.mp hh h)).1
  exact bounded_product hn hs hc

lemma scale_product {a b : ℕ} (h1 : a^(2^i) ≤ n^depthAt i)
    (h2 : b^(2^(i+1)) ≤ n^slots (i+1)) : (a*b)^(2^i) ≤ n^slots i := by
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) ?_
  have hx : depthAt i * 2 + slots (i+1) = slots i * 2 := by unfold depthAt slots;omega
  calc
    _ = (a^(2^i))^2 * b^(2^(i+1)) := by
      rw [mul_pow a b,mul_pow _ _ 2,← pow_mul b,pow_succ (2:ℕ) i]
    _ ≤ (n^depthAt i)^2 * n^slots (i+1) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) h2
    _ = _ := by rw [← pow_mul n (depthAt i),← pow_add,hx,pow_mul]

theorem glued_fit {A : Basket} (hn : 1 ≤ n) (ha : valid A (Cap.primesTo (cut n (i+1))))
    (hf : fits n (i+1) A) : fits n i (glued (digit n i) A) := by
  intro V hv
  obtain ⟨⟨S,T⟩,h,rfl⟩ := mem_image.mp hv
  obtain ⟨hs,ht⟩ := mem_product.mp h
  have hd : Disjoint S T := (separate ..).mono ((selected ..).sub hs) (ha.sub ht)
  have he : modulus (S ∪ T) = modulus S * modulus T := prod_union hd
  change modulus (S ∪ T) ^ (2^i) ≤ _
  rw [he]
  exact scale_product (digit_power hn hs) (hf _ ht)

#print axioms terminal_fit
#print axioms digit_power
#print axioms glued_fit

end ZwsAudit.Twins
end
