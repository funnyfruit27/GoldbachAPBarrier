import ZwsCheckPrimeMarkMulti

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def lateLevel (l : ℕ) := 7*l
def roughLevel (l : ℕ) := 8*l+20

lemma far_spare (l : ℕ) : slots (roughLevel l) * 2^(lateLevel l) ≤ 2^(roughLevel l) := by
  have hs : slots (8*l+20) ≤ 2^(l+20) := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show l+1+20=l+20+1 by omega,pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      unfold slots
      omega
  unfold lateLevel roughLevel
  rw [show 2^(8*l+20) = (2:ℕ)^(l+20)*2^(7*l) by rw [← pow_add];congr 1;omega]
  exact Nat.mul_le_mul_right _ hs


def firstLevel (l : ℕ) := 5*l
def lowAt (n l : ℕ) := ceilingAt n (firstLevel l)
def highAt (n l : ℕ) := ceilingAt n (lateLevel l)

lemma multi_one (hp : 0 < p) (Y : ℕ) : multi Y 1 p = 1 := by
  have hu : 1 ∈ p.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩
  rw [multi,sum_eq_single_of_mem 1 hu]
  · simp [part_one]
  intro d hd h1
  have h2 := Nat.pos_of_mem_divisors hd
  rw [ite_eq_right (by omega : ¬ d ≤ 1),mul_zero]

def incomeAt (n Y D p : ℕ) := multi Y D p * modelValue n p
def multiTotal (n i j a b Y D : ℕ) := ∑ p ∈ kept n i j a b, incomeAt n Y D p

theorem multi_transfer (hd : distribution n i j k a b ε) (hD : 1 ≤ D)
    (h : D*(cut n k)^4 ≤ standard n) (Y : ℕ) :
    |tally n i j a b - multiTotal n i j a b Y D| ≤ ε * capacityAt n := by
  have hh := hd _ _ (box_ok (by rw [mul_one];exact h : D*1*(cut n k)^4 ≤ standard n))
    (square_disk Y _ _ _)
  rw [← multi_difference n i j a b hD le_rfl] at hh
  have he : multiSum n i j a b Y D 1 = multiTotal n i j a b Y D := by
    refine sum_congr rfl fun p hp => ?_
    have hv := (both_here (mem_filter.mp hp).1).2.1
    rw [multi_one (Nat.sub_pos_of_lt hv),mul_one,incomeAt]
  rw [he,abs_sub_comm] at hh
  exact hh

lemma roughLevel_grows : Tendsto roughLevel atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m] with l hl
  unfold roughLevel
  omega

theorem multi_payment (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    ∀ a b, Piece n a b → ∀ D Y, 1 ≤ D → D*(cut n (lateLevel l))^4 ≤ standard n →
      |exactPairs n a b - (opportunity n a b + multiTotal n (roughLevel l) j a b Y D)| ≤
        ε * capacityAt n := by
  obtain ⟨C,_,hc⟩ := Crown.signed_rate g
  obtain ⟨K,_,hk⟩ := wide_rate g
  filter_upwards [roughLevel_grows.eventually (Crown.rate_small (C+K) he),
    roughLevel_grows.eventually (eventually_ge_atTop 30)] with l h1 h2
  filter_upwards [hc _ h2,hk _ _ h2 (far_spare l)] with j h3 h4
  filter_upwards [h3,h4,eventually_ge_atTop 2] with n ha hb hn ev a b hw D Y hd hD
  refine (abs_sub_le _ (Strip.estimate n (roughLevel l) j a b) _).trans ?_
  have hm := multi_transfer (hb ev a b hw) hd hD Y
  have he := mul_le_mul_of_nonneg_right h1.le (capacity_nonneg hn ev)
  rw [Strip.estimate,add_sub_add_left_eq_sub]
  exact (add_le_add (ha ev a b hw) hm).trans (by linarith only [he])

#print axioms far_spare
#print axioms multi_one
#print axioms multi_transfer
#print axioms roughLevel_grows
#print axioms multi_payment

end ZwsAudit.PrimeMark
end
