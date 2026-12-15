import ZwsCheckTuneAbel

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def length (a b : ℕ) : ℝ := ((Ioc a b).card:ℝ)

def bill (n a b Q : ℕ) (C T : ℝ) :=
  ((8*Q:ℕ):ℝ) * envelope n ^ 2 * (C * apErr n) +
  ((8*Q:ℕ):ℝ) * envelope n ^ 2 * (((8*Q:ℕ):ℝ) * envelope n ^ 2 * 2) +
  length a b * T

structure Ready (n Q : ℕ) (C T : ℝ) : Prop where
  big : 72 ≤ n
  high : 8 ≤ log n
  startQ : 1 ≤ Q
  small : ((8*Q:ℕ):ℝ) ≤ √(n:ℝ)
  ap : Windows.UniformAP C
  nn : 0 ≤ T
  approx : ∀ X, Q ≤ X → X ≤ 8*Q → |truncSigma n X - sigma n| ≤ T

lemma Ready.room (h : Ready n Q C T) (hw : Frame n a b) : 8*Q ≤ a :=
  by exact_mod_cast h.small.trans hw.root

lemma Ready.limit (h : Ready n Q C T) : 8*Q ≤ n := by
  have hw := (full n).frame h.big h.high
  exact (h.room hw).trans (hw.sorted.trans hw.ab.2.2)

lemma Ready.pos (h : Ready n Q C T) : 1 ≤ n := by have := h.big;omega

lemma Ready.Qle (h : Ready n Q C T) : Q ≤ n := by have := h.limit;omega

lemma Ready.cost_nn (h : Ready n Q C T) (a b : ℕ) : 0 ≤ bill n a b Q C T := by
  have := h.ap.1
  have := h.nn
  unfold bill apErr length
  positivity

lemma length_back (hw : Frame n a b) :
    length (reverseCut n b) (reverseCut n a) = length a b := by
  rw [length,length,Nat.card_Ioc,Nat.card_Ioc]
  congr 1
  have := hw.upper
  have := hw.sorted
  unfold reverseCut
  omega

lemma stable.change {f : ℕ → ℝ} (h : stable a b (fun p => f p - L) C)
    (hy : |L-θ| ≤ T) :
    stable a b (fun p => f p - θ) (C + length a b * T) := by
  intro j ha hb
  have hx : length a j ≤ length a b := Nat.cast_le.mpr (card_le_card
    (Ioc_subset_Ioc le_rfl hb))
  have ht' := mul_le_mul hx hy (abs_nonneg _) (by unfold length;positivity)
  have he : ∑ p ∈ Ioc a j, (f p - θ) =
      (∑ p ∈ Ioc a j, (f p - L)) + length a j * (L-θ) := by
    simp only [length,sum_sub_distrib,sum_const,nsmul_eq_mul];ring
  rw [he]
  refine (abs_add_le ..).trans (add_le_add (h j ha hb) ?_)
  rw [abs_mul,abs_of_nonneg (by unfold length; positivity : 0 ≤ length a j)]
  exact ht'

#print axioms Ready.room
#print axioms length_back
#print axioms stable.change

end ZwsAudit.Tune
end
