import ZwsCheckRougherDual

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def chooser (v : ℕ → ℝ) (c : ℝ) (d : ℕ) :=
  if d = 1 then 1 else if 0 ≤ v d then c else -c

lemma choice_valid (v : ℕ → ℝ) (hc : |C| ≤ 1) : Colors (chooser v C) := by
  refine ⟨by simp [chooser],fun d => ?_⟩
  unfold chooser
  split_ifs <;> simp [hc]

lemma choice_value (hM : 1 ≤ M) (n a b Q : ℕ) (c : ℝ) :
    mixedValue n a b Q M (chooser (groupValue n a b Q M) c) =
      groupValue n a b Q M 1 + c * others n a b Q M := by
  rw [grouped n a b Q hM,← add_sum_erase _ _ (Nat.mem_divisors.mpr
    ⟨one_dvd M,by omega⟩ : 1 ∈ M.divisors),others,mul_sum]
  congr 1
  · simp [chooser]
  refine sum_congr rfl fun d hd => ?_
  rw [chooser,ite_eq_right (mem_erase.mp hd).1]
  split
  · rename_i he
    rw [abs_of_nonneg he,mul_comm]
  rename_i he
  rw [abs_of_neg (lt_of_not_ge he)]
  ring

theorem by_duality (hM : 1 ≤ M)
    (hh : ∀ f, Colors f → |errorAt n a b - mixedValue n a b Q M f| ≤ T) :
    variation n a b Q M ≤ T := by
  have h1 := hh _ (choice_valid (groupValue n a b Q M) (C:=1) (by norm_num))
  have h2 := hh _ (choice_valid (groupValue n a b Q M) (C:=-1) (by norm_num))
  rw [choice_value hM] at h1 h2
  rw [variation,← le_sub_iff_add_le,abs_le]
  exact ⟨by linarith only [(abs_le.mp h1).1],by linarith only [(abs_le.mp h2).2]⟩

theorem total_variation (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ z, useful n (2*j+29) z → ∀ U, tiny z U →
      ∀ a b, Piece n a b →
      variation n a b (standard n) (modulus U) ≤ 2 * allowance n j := by
  filter_upwards [dual g j] with n hh ev z hz U hu a b hw
  exact by_duality (mod_pos hu.primes) (fun f hf => hh ev z hz U hu f hf a b hw)

#print axioms choice_value
#print axioms by_duality
#print axioms total_variation

end ZwsAudit.Rougher
end
