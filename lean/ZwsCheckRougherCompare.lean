import ZwsCheckRougherMix

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {u : ℕ → ℝ}

def predicted (n a b Q : ℕ) (u : ℕ → ℝ) : ℝ := opportunity n a b + restricted n a b Q u

theorem Rules.compare (hu : Rules Q u) (h : Ready n Q C T) (hw : Piece n a b) :
    |exactPairs n a b - predicted n a b Q u| ≤ fee n * bill n a b Q C T := by
  have hf := hw.frame h.big h.high
  have h2 := h.reverse hw
  have h3 := hu.evaluate h hf b hf.sorted le_rfl
  have he : exactPairs n a b - predicted n a b Q u =
      (∑ p ∈ Ioc a b, (ZwsAudit.theta (n-p) * profile Q p - sigma n)) -
      (∑ p ∈ Ioc a b, filtered Q u (n-p) * rest Q p) := by
    rw [half_character,predicted,opportunity,length,hu.identity h hw,
      ← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by unfold pairValue rest;ring
  rw [he]
  exact (abs_sub ..).trans ((add_le_add h2 h3).trans (payment h _ _))

theorem uniform (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q → ∀ u, Rules Q u → ∀ a b, Piece n a b →
      |exactPairs n a b - predicted n a b Q u| ≤ loss n Q a b ε := by
  filter_upwards [set_up g he] with n h ev Q hq u hu a b hw
  obtain ⟨_,_,hr,hv⟩ := h ev Q hq
  exact (hu.compare hr hw).trans (hv a b)

#print axioms Rules.compare
#print axioms uniform

end ZwsAudit.Rougher
end
