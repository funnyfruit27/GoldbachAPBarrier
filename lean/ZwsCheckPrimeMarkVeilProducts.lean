import ZwsCheckPrimeMarkVeilLocal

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

structure BandData (n : ℕ) (α θ : ℝ) (m : ℕ) : Prop where
  hn : 1 ≤ n
  ha : 0 < α
  ht : 0 < θ
  hv : θ < 1
  good : ringReady n α θ m

lemma BandData.sub (h : BandData n α θ m) (i : ℕ) :
    ringBand n α θ i ⊆ (lawMod n α).primeFactors := ringBand_sub h.hn h.ha h.ht h.hv i

def rawProduct (n : ℕ) (α θ : ℝ) (m : ℕ) (both : Bool) (x : ZMod (lawMod n α)) :=
  ∏ i ∈ range m, ringFace n (ringBand n α θ i) both x

def unitProduct (n : ℕ) (α θ : ℝ) (m k : ℕ) :=
  ∏ i ∈ range m, pulse n (ringBand n α θ i) k

lemma rawProduct_bound (h : BandData n α θ m) (both : Bool) (x : ZMod (lawMod n α)) :
    |rawProduct n α θ m both x| ≤ 1 := by
  rw [rawProduct,Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  exact fun i hi => ringFace_bound (h.good i hi) both x

lemma raw_cancels (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (both : Bool) (f : ZMod d → ℝ) :
    (∑ x : ZMod (lawMod n α), f (ZMod.castHom hd (ZMod d) x) * rawProduct n α θ m both x) = 0 := by
  obtain ⟨i,hi,hc⟩ := hc
  obtain ⟨e,hde,he,hfree,hout⟩ := probe_lift hd (h.sub i) hc
  let _ : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (law_pos n α)).ne'⟩
  let g (x : ZMod e) := f (ZMod.castHom hde (ZMod d) x) *
    ∏ j ∈ (range m).erase i, ringFace n (ringBand n α θ j) both x
  have ht (j) (hj : j ∈ (range m).erase i) (q) (hq : q ∈ ringBand n α θ j) : q ∣ e :=
    hout _ (mem_sdiff.mpr ⟨h.sub j hq,fun hh => (mem_erase.mp hj).1
      (ringBand_unique h.hn h.ha h.ht h.hv hq hh)⟩)
  refine Eq.trans ?_ (ringFace_zero he (h.sub i) hfree (h.good i hi) both g)
  refine sum_congr rfl fun x _ => ?_
  have hp :
      (∏ j ∈ (range m).erase i, ringFace n (ringBand n α θ j) both x) =
      ∏ j ∈ (range m).erase i, ringFace n (ringBand n α θ j) both (ZMod.castHom he (ZMod e) x) :=
    prod_congr rfl fun j hj => ringFace_project he (ht j hj) n both x
  rw [rawProduct,← prod_erase_mul _ _ hi,hp,← mul_assoc]
  simp only [g,cast_reduce]

lemma marked_cancels (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * unitProduct n α θ m (twinVal n u)) = 0 := by
  obtain ⟨i,hi,hc⟩ := hc
  have hs := h.sub i
  obtain ⟨e,hde,he,hfree,hout⟩ := probe_lift hd hs hc
  let _ : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (law_pos n α)).ne'⟩
  let g (x : ZMod e) := f (ZMod.castHom hde (ZMod d) x) *
    ∏ j ∈ (range m).erase i, pulse n (ringBand n α θ j) ((n:ZMod e)-x).val
  have ht (j) (hj : j ∈ (range m).erase i) (q) (hq : q ∈ ringBand n α θ j) : q ∣ e :=
    hout _ (mem_sdiff.mpr ⟨h.sub j hq,
      fun hh => (mem_erase.mp hj).1 (ringBand_unique h.hn h.ha h.ht h.hv hq hh)⟩)
  refine Eq.trans ?_ (pulse_zero he hs hfree n g)
  refine sum_congr rfl fun u _ => ?_
  have hp :
      (∏ j ∈ (range m).erase i, pulse n (ringBand n α θ j) (twinVal n u)) =
      ∏ j ∈ (range m).erase i, pulse n (ringBand n α θ j)
        ((n:ZMod e) - ZMod.castHom he (ZMod e) (u:ZMod (lawMod n α))).val :=
    prod_congr rfl fun j hj => pulse_project he (ht j hj) n u
  rw [unitProduct,← prod_erase_mul _ _ hi,hp,← mul_assoc]
  simp only [unitProbe,g,cast_reduce]

#print axioms BandData.sub
#print axioms rawProduct_bound
#print axioms raw_cancels
#print axioms marked_cancels

end ZwsAudit.PrimeMark
end
