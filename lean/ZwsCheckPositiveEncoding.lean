import ZwsCheckPositiveParameters
import ZwsCheckSieveFundamental

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {J : Finset (Finset ℕ)} {P : Finset ℕ} {h m : ℕ} {f : ℕ → Fin h}

def encode (J : Finset (Finset ℕ)) (d : ℕ) :=
  ∑ S ∈ J, if modulus S = d then (-1:ℝ)^S.card else 0

theorem encode_le (hj : ∀ S ∈ J, ∀ p ∈ S, Nat.Prime p) (d : ℕ) :
    |encode J d| ≤ 1 := by
  unfold encode
  by_cases he : ∃ S ∈ J, modulus S = d
  · obtain ⟨S,hS,hd⟩ := he
    rw [sum_eq_single_of_mem S hS,ite_eq_left hd,abs_pow,abs_neg,abs_one,one_pow]
    intro T hT ht
    exact ite_eq_right fun h' => ht (mod_inj (hj T hT) (hj S hS) (h'.trans hd.symm))
  push Not at he
  rw [sum_eq_zero (fun S hS => ite_eq_right (he S hS)),abs_zero]
  exact zero_le_one

theorem encode_alt (hj : ∀ S ∈ J, ∀ p ∈ S, Nat.Prime p)
    (hx : ∀ S ∈ J, modulus S ≤ D) (r : ℕ) :
    profile D (encode J) r = alt J (flag r) := by
  unfold profile encode alt
  have ht (d : ℕ) :
      (if d ∣ r then ∑ S ∈ J, (if modulus S = d then (-1:ℝ)^S.card else 0) else 0) =
      ∑ S ∈ J, (if d ∣ r then (if modulus S = d then (-1:ℝ)^S.card else 0) else 0) := by
    by_cases h' : d ∣ r <;> simp [h']
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_eq_single_of_mem (modulus S) (mem_Icc.mpr ⟨mod_pos (hj S hS),hx S hS⟩),
    flag_mod r (hj S hS),flag]
  · split <;> simp
  · intro d _ hd
    simp [Ne.symm hd]

theorem top_prime (hp : ∀ q ∈ P, Nat.Prime q) (f : ℕ → Fin h) (m : ℕ) :
    ∀ S ∈ Sieve.top P f m, ∀ p ∈ S, Nat.Prime p :=
  fun _ hS p hp' => hp p (mem_powerset.mp (mem_filter.mp hS).1 hp')

theorem top_le (hh : 0 < h) (hx : 0 ≤ x) (hp : ∀ q ∈ P, Nat.Prime q)
    (hf : partitionOK P x f) (hd : level x m ≤ D) :
    ∀ S ∈ Sieve.top P f m, modulus S ≤ D := fun _ hS =>
  Nat.cast_le (α:=ℝ) |>.mp ((level_spec hh hx hp hf (top_sub _ _ _ hS)).2.2.trans hd)

theorem top_bracket (hh : 0 < h) (hx : 0 ≤ x) (hp : ∀ q ∈ P, Nat.Prime q)
    (hf : partitionOK P x f) (m r : ℕ) :
    Sieve.density (flag r) P ≤ alt (Sieve.top P f m) (flag r) :=
  (brackets (P:=P) (b:=f) (a:=flag r) (t':=ltSum) m hh hx
    (fun q hq => ⟨(flag_bounds _ _).1, (flag_bounds _ _).2, prime_log (hp q hq),
      (hf q hq).1⟩)).2.2.1

#print axioms encode_le
#print axioms encode_alt
#print axioms top_le
#print axioms top_bracket

end ZwsAudit.Positive
end
