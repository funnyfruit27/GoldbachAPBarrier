import ZwsCheckPrimeMarkVeilDual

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

structure SpotWitness (n M Q : ℕ) [NeZero M] (W : ZMod M → ℝ) : Prop where
  bounded : ∀ x, |W x| ≤ 1
  paired : ∀ x, doubleSpot n x * W x = doubleSpot n x
  silent : ∀ f, Solo n M Q f → (∑ x, f x * W x) = 0

lemma dual_zero (h : BandData n α θ m) (hs : ∀ d, 1 ≤ d → d ≤ Q → ShelfTest n α θ m d)
    (f : ZMod (lawMod n α) → ℝ) (hf : Solo n (lawMod n α) Q f) :
    (∑ x, f x * rawProduct n α θ m true x) = 0 := by
  induction hf with
  | zero => simp
  | plain hd hc g => exact raw_cancels h hd (hs _ (Nat.pos_of_dvd_of_pos hd (law_pos n α)) hc) true g
  | left hd hc g => exact dual_left h hd (hs _ (Nat.pos_of_dvd_of_pos hd (law_pos n α)) hc) g
  | right hd hc g => exact dual_right h hd (hs _ (Nat.pos_of_dvd_of_pos hd (law_pos n α)) hc) g
  | add _ _ h1 h2 => simp only [add_mul,sum_add_distrib,h1,h2,add_zero]
  | scale c _ h1 => simp only [mul_assoc,←mul_sum,h1,mul_zero]

theorem dual_all (hb : 0 ≤ β) (ha : β < α) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ W : ZMod (lawMod n α) → ℝ, SpotWitness n (lawMod n α) (powerAt n β) W := by
  have hp := hb.trans_lt ha
  obtain ⟨θ,ht,hv,m,hm⟩ := ring_choice hb ha
  have hv' : θ < 1 := by linarith
  filter_upwards [ring_ready hp ht hv m,eventually_ge_atTop 2] with n h hn ev
  have hh : BandData n α θ m := ⟨by omega,hp,ht,hv',h ev⟩
  exact ⟨rawProduct n α θ m true,rawProduct_bound hh true,dual_unit hh,
    dual_zero hh (fun _ hd hc => shelf_all hn hp ht hv' hm hd hc)⟩

variable [NeZero M] {v₀ f : ZMod M → ℝ}

lemma unitFlag_nonneg (x : ZMod M) : 0 ≤ unitFlag x := by
  rw [unitFlag]
  split <;> norm_num

def pairSignal (n : ℕ) (C : ℝ) (x : ZMod M) := doubleSpot n x * C

lemma pairSignal_pos (n : ℕ) (hc : 0 ≤ C) (x : ZMod M) : 0 ≤ pairSignal n C x :=
  mul_nonneg (mul_nonneg (unitFlag_nonneg _) (unitFlag_nonneg _)) hc

lemma SpotWitness.fixed (h : SpotWitness n M Q v₀) (C : ℝ) (x : ZMod M) :
    pairSignal n C x * v₀ x = pairSignal n C x := by
  rw [pairSignal,mul_right_comm,h.paired]

theorem SpotWitness.best (h : SpotWitness n M Q v₀) (hc : 0 ≤ C) (hf : Solo n M Q f) :
    (∑ x : ZMod M, |pairSignal n C x - 0|) ≤ ∑ x, |pairSignal n C x - f x| := by
  have he : (∑ x, (pairSignal n C x - f x)*v₀ x) = ∑ x : ZMod M, |pairSignal n C x - 0| := by
    simp only [sub_mul,sum_sub_distrib,h.fixed,h.silent f hf,sub_zero,
      abs_of_nonneg (pairSignal_pos n hc _)]
  rw [← he]
  refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.bounded x)

#print axioms dual_zero
#print axioms dual_all
#print axioms unitFlag_nonneg
#print axioms pairSignal_pos
#print axioms SpotWitness.fixed
#print axioms SpotWitness.best

end ZwsAudit.PrimeMark
end
