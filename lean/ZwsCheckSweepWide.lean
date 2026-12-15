import ZwsCheckSweepSame

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def ceilingAt (n k : ℕ) := standard n / (Twins.cut n k)^4

lemma wide_ok (hk : 4 ≤ k) (hb : 1 ≤ Twins.cut n k) :
    rangeAt n k (ceilingAt n k) := by
  have h1 : Twins.cut n k ^ 4 ≤ standard n := by
    rw [std_cut]
    have hh := Nat.pow_le_pow_left (cut_dec n hk) 4
    refine hh.trans ?_
    have hv (r : ℕ) : Twins.cut n (r+1)^2 ≤ Twins.cut n r := by rw [Twins.cut,sq];exact Nat.sqrt_le _
    calc
      _ = (Twins.cut n 4^2)^2 := by rw [← pow_mul]
      _ ≤ Twins.cut n 3 ^ 2 := Nat.pow_le_pow_left (hv 3) 2
      _ ≤ Twins.cut n 2 := hv 2
  exact ⟨Nat.div_pos h1 (by positivity),Nat.div_mul_le_self _ _⟩

lemma ceiling_iff (hb : 1 ≤ Twins.cut n k) : rangeAt n k D ↔ 1 ≤ D ∧ D ≤ ceilingAt n k := by
  rw [rangeAt,ceilingAt,Nat.le_div_iff_mul_le (by positivity : 0 < Twins.cut n k ^ 4)]

lemma wide_count_at (hi : 4 ≤ i) (hn : 2 ≤ n) (ev : Even n)
    (hz : 4 ≤ Twins.cut n i) (hb : 1 ≤ Twins.cut n k) (hl : 0 < log n)
    (ha : ∀ D : ℕ, rangeAt n k D → ∀ c : Bool,
      (1/4-1/16)*capacityAt n ≤ -complete n i j D c)
    (hD : 1 ≤ D) (hx : D ≤ ceilingAt n k) (c : Bool) :
    share i * capacityAt n / log n ^ 2 ≤ (reversedAt n i j D c).card :=
  many_reversals (j:=j) (c:=c) (D:=D) hi hn ev hz hl
    (ha D ((ceiling_iff hb).mpr ⟨hD,hx⟩) c)

lemma cut_ge_nat (i u : ℕ) : ∀ᶠ n : ℕ in atTop, u ≤ Twins.cut n i := by
  filter_upwards [cut_large i 0 u] with n h1
  rw [pow_zero,mul_one] at h1
  exact Nat.cast_le.mp h1

theorem counts (g : Global) (k : ℕ) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ D : ℕ, 1 ≤ D → D ≤ ceilingAt n k → ∀ c : Bool,
        share i * capacityAt n / log n ^ 2 ≤ (reversedAt n i j D c).card := by
  obtain ⟨t,ht,h⟩ := forced g k (by norm_num : (0:ℝ)<1/16)
  refine ⟨t,ht,?_⟩
  intro i hi
  have hi4 : 4 ≤ i := le_trans (show 4 ≤ 20 by decide) (ht.trans hi)
  obtain ⟨s,hs,hh⟩ := h i hi
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [hh j hj,eventually_ge_atTop (2:ℕ),logNatTop.eventually (eventually_gt_atTop 0),
    cut_ge_nat i 4,cut_ge_nat k 1] with n ha hn hl hz hb ev hm D hD hx c
  exact wide_count_at (n:=n) (j:=j) (k:=k) (D:=D) hi4 hn ev hz hb hl (ha ev hm) hD hx c

#print axioms wide_ok
#print axioms ceiling_iff
#print axioms counts

end ZwsAudit.Sweep
end
