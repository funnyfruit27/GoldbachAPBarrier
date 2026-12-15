import ZwsCheckPrimeMarkPulseLift
import ZwsCheckPrimeMarkPulseMiss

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

def waveSign (n : ℕ) (α : ℝ) (m t : ℕ) :=
  ∏ i ∈ range m, pulse n (pulseBand n α i) t

def waveBias (n : ℕ) (α : ℝ) (m t : ℕ) := 1-waveSign n α m t/3

lemma wave_cancel (hn : 1 ≤ n) (ha : 0 < α) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : Misses n α m d) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * waveSign n α m (twinVal n u)) = 0 := by
  obtain ⟨i,hi,hc⟩ := hc
  have hs := pulseBand_sub hn ha i
  obtain ⟨e,hde,he,hfree,hout⟩ := probe_lift hd hs hc
  let _ : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (law_pos n α)).ne'⟩
  let g (x : ZMod e) := f (ZMod.castHom hde (ZMod d) x) *
    ∏ j ∈ (range m).erase i, pulse n (pulseBand n α j) ((n:ZMod e)-x).val
  have ht (j) (hj : j ∈ (range m).erase i) (q) (hq : q ∈ pulseBand n α j) : q ∣ e :=
    hout _ (mem_sdiff.mpr ⟨pulseBand_sub hn ha j hq,
      fun hh => (mem_erase.mp hj).1 (pulseBand_unique hn ha hq hh)⟩)
  refine Eq.trans ?_ (pulse_zero he hs hfree n g)
  refine sum_congr rfl fun u _ => ?_
  have hp :
      (∏ j ∈ (range m).erase i, pulse n (pulseBand n α j) (twinVal n u)) =
      ∏ j ∈ (range m).erase i, pulse n (pulseBand n α j)
        ((n:ZMod e) - ZMod.castHom he (ZMod e) (u:ZMod (lawMod n α))).val :=
    prod_congr rfl fun j hj => pulse_project he (ht j hj) n u
  rw [waveSign,← prod_erase_mul _ _ hi,hp,← mul_assoc]
  simp only [unitProbe,g,cast_reduce]

theorem wave_hidden (hn : 1 ≤ n) (ha : 0 < α) (m : ℕ) :
    Invisible n (lawMod n α) (Misses n α m) (waveBias n α m) := by
  intro d _ hd hc f
  simp only [waveBias,mul_sub,mul_one,← mul_div_assoc,sum_sub_distrib,← sum_div,
    wave_cancel hn ha hd hc,zero_div,sub_zero]

#print axioms wave_cancel
#print axioms wave_hidden

end ZwsAudit.PrimeMark
end
