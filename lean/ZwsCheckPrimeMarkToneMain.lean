import ZwsCheckPrimeMarkTonePair

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma slow_room (hn : 40000 ≤ n) :
    ToneRoom (central n) (powerAt n (1/2)) (powerAt n (1/2)/64)
      (Coupled.start n+1) (n/8) := by
  let q := powerAt n (1/2)
  obtain ⟨hx,hy⟩ := floor_sqrt_bounds n
  have hz : 200 ≤ q := by
    by_contra! h
    have ht := Nat.pow_le_pow_left (by omega : q+1 ≤ 200) 2
    change n < (q+1)^2 at hy
    omega
  have hd : 16 * (q/64 * (4*q)) ≤ n := by
    apply le_trans _ hx
    rw [sq]
    calc
      _ = (q/64*64)*q := by ring
      _ ≤ q*q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  change ToneRoom (central n) q (q/64) _ _
  refine ⟨by omega,by omega,?_⟩
  rw [Coupled.central_eq (by omega : 1 ≤ n),Coupled.start,Coupled.stop]
  intro p hp
  rw [mem_Ico] at hp
  rw [mem_Ioc]
  omega

theorem interval_tables (hn : 40000 ≤ n) :
    (2 * (central n).card ≤ 5 * (n/8) ∧ n/8 ≤ (central n).card) ∧
    (∃ u v : ℕ → ℝ, CloseTables (central n) (powerAt n (1/2))
      (powerAt n (1/2)/64) (n/8) u v) ∧
    (∀ {u v : ℕ → ℝ}, (∀ d : ℕ, 0 < d → d ≤ powerAt n (1/2) →
      ∀ a : ZMod d, gridResidue n u a = gridResidue n v a) →
      ∀ p ∈ central n, u p = v p) := by
  refine ⟨?_,(slow_room hn).close,fun h => grid_injective hn h⟩
  rw [Coupled.central_eq (by omega : 1 ≤ n),Nat.card_Ioc,Coupled.start,Coupled.stop]
  omega

theorem slow_cost (hn : 40000 ≤ n) :
    FitsGrid n (powerAt n (1/2)) (slowCos (powerAt n (1/2))) ∧
    ∀ {ι : Type} (s : Finset ι) (B : ι → GridRead (powerAt n (1/2))) (c : ι → ℝ),
      (∀ i ∈ s, ∀ v, |(B i).test v| ≤ c i) →
      (∀ p ∈ central n, (∑ i ∈ s, (B i).val p) = slowCos (powerAt n (1/2)) p) →
      2^(powerAt n (1/2)/64-1) ≤ ∑ i ∈ s, c i :=
  ⟨fits_sqrt hn _,fun s B c => (slow_room hn).cost (by omega) s B c⟩

#print axioms slow_room
#print axioms interval_tables
#print axioms slow_cost

end ZwsAudit.PrimeMark
end
