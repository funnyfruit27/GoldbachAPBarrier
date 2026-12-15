import ZwsCheckWindowsLcm

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {F : Tiles}

structure Layout (n : ℕ) (F : Tiles) : Prop where
  large : 72 ≤ n
  high : 8 ≤ Real.log n
  law : lawful n F

lemma Layout.frame (h : Layout n F) {w : ℕ × ℕ} (hw : w ∈ F) : Frame n w.1 w.2 :=
  (h.law.1 _ hw).frame h.large h.high
lemma Layout.all (h : Layout n F) : Frame n (start n) (stop n) :=
  (full n).frame h.large h.high

def flipCut (n : ℕ) (w : ℕ × ℕ) := (reverseCut n w.2, reverseCut n w.1)

lemma pull {w : ℕ × ℕ} (hw : Frame n w.1 w.2)
    (hp : p ∈ Coupled.interior (flipCut n w)) : n-p ∈ Coupled.interior w := by
  have h1 := hw.upper
  have h2 := hw.sorted
  have h3 := hw.large
  simp only [Coupled.interior,flipCut,mem_Ioc,reverseCut] at hp ⊢
  omega

lemma Layout.inj (h : Layout n F) : Set.InjOn (flipCut n) ↑F := by
  intro w hw v hv he
  have h1 := (h.frame hw).ab
  have h2 := (h.frame hv).ab
  have h3 := (h.frame hw).upper
  have h4 := (h.frame hv).upper
  have h5 := h.large
  simp only [flipCut,Prod.mk.injEq,reverseCut] at he
  exact Prod.ext (by omega) (by omega)

lemma Layout.turn (h : Layout n F) : Layout n (F.image (flipCut n)) := by
  refine ⟨h.large,h.high,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (h.law.1 _ hv).back (le_trans (by decide : 2 ≤ 72) h.large)
  intro w hw v hv hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  exact disjoint_left.mpr fun _ hp hq =>
    disjoint_left.mp (h.law.2 hu hz (fun e => hne (congrArg (flipCut n) e)))
      (pull (h.frame hu) hp) (pull (h.frame hz) hq)

theorem Layout.pack (h : Layout n F) {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ w ∈ F, ∑ p ∈ Ioc w.1 w.2, f p ≤ ∑ p ∈ Ioc (start n) (stop n), f p := by
  have hx : F.biUnion Coupled.interior ⊆ Ioc (start n) (stop n) := by
    intro p hp
    obtain ⟨w,hw,hp⟩ := mem_biUnion.mp hp
    have hu := h.law.1 _ hw
    exact Ioc_subset_Ioc hu.left hu.right hp
  change (∑ w ∈ F, ∑ p ∈ Coupled.interior w, f p) ≤ _
  rw [← sum_biUnion h.law.2 (f:=f)]
  exact sum_le_sum_of_subset_of_nonneg hx fun p _ _ => hf p

#print axioms Layout.inj
#print axioms Layout.turn
#print axioms Layout.pack

end ZwsAudit.Windows
end
