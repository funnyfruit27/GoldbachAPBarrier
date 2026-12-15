import ZwsCheckPrimeMarkVeilLimit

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

structure StableOdds (B D : ℝ) : Prop where
  bpos : 0 < B
  dpos : 0 < D
  bhalf : B < 1/2
  dhalf : D < 1/2
  feasible : B*(1-D) < 1-2*B+B*D

def ringReady (n : ℕ) (α θ : ℝ) (m : ℕ) : Prop :=
  ∀ i ∈ range m,
    StableOdds (Sieve.base (ringBand n α θ i)) (Sieve.density (localMass n) (ringBand n α θ i))

lemma ring_stable (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1/2) (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      StableOdds (Sieve.base (ringBand n α θ i)) (Sieve.density (localMass n) (ringBand n α θ i)) := by
  have h1 : θ < 1 := by linarith
  have hs := ringLayer_pos ha ht (i+1)
  have hh : 0 < lawScale (ringLayer α θ (i+1)) := div_pos (by positivity) hs
  have hd := (unitCorr_tends (ringLayer_pos ha ht i)).div (unitCorr_tends hs) hh.ne'
  rw [ring_scale_step ha ht] at hd
  have hb := ring_base ha ht h1 i
  have hk : θ*(1-θ) < 1-2*θ+θ*θ := by
    nlinarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hv)]
  have hf := (hb.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hd)).eventually_lt
    (((tendsto_const_nhds (x:=(1:ℝ))).sub (hb.const_mul 2)).add (hb.mul hd)) hk
  filter_upwards [hb.eventually (lt_mem_nhds ht),hd.eventually (lt_mem_nhds ht),
    hb.eventually (gt_mem_nhds hv),hd.eventually (gt_mem_nhds hv),
    hf,eventually_ge_atTop 2,power_ge hs 4] with n h2 h3 h4 h5 h6 hn hz ev
  rw [ring_unit_eq hn ev ha ht h1 hz]
  exact ⟨h2,h3,h4,h5,h6⟩

theorem ring_ready (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1/2) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ringReady n α θ m := by
  induction m with
  | zero => exact Eventually.of_forall fun n _ i hi => by simp at hi
  | succ m ih =>
    filter_upwards [ih,ring_stable ha ht hv m] with n h1 h2 ev i hi
    rw [range_add_one,mem_insert] at hi
    rcases hi with h|h
    · subst i;exact h2 ev
    exact h1 ev i h

#print axioms ring_stable
#print axioms ring_ready

end ZwsAudit.PrimeMark
end
