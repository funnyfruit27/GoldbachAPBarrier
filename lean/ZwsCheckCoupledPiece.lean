import ZwsCheckCoupledCompare

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def start (n : ℕ) := (3*n-1)/8
def stop (n : ℕ) := 5*n/8
def reverseCut (n t : ℕ) := n-t-1

structure Piece (n a b : ℕ) : Prop where
  left : start n ≤ a
  sorted : a ≤ b
  right : b ≤ stop n

theorem central_eq (hn : 1 ≤ n) : central n = Ioc (start n) (stop n) := by
  ext p
  rw [central_mem hn,mem_Ioc,start,stop]
  omega

theorem full (n : ℕ) : Piece n (start n) (stop n) :=
  ⟨le_rfl,by unfold start stop;omega,le_rfl⟩

theorem reverse_left (hn : 2 ≤ n) : reverseCut n (start n) = stop n := by
  unfold start reverseCut stop
  omega

theorem reverse_right (hn : 2 ≤ n) : reverseCut n (stop n) = start n := by
  unfold start reverseCut stop
  omega

theorem Piece.back (h : Piece n a b) (hn : 2 ≤ n) :
    Piece n (reverseCut n b) (reverseCut n a) := by
  have h1 := h.left
  have h2 := h.right
  have h3 := h.sorted
  have h4 := reverse_left hn
  have h5 := reverse_right hn
  unfold reverseCut at *
  exact ⟨by omega,by omega,by omega⟩

theorem Piece.frame (h : Piece n a b) (hn : 72 ≤ n) (hl : 8 ≤ log n) : Frame n a b := by
  have h1 := h.left
  have h2 := h.right
  unfold start at h1
  unfold stop at h2
  exact ⟨by omega,hl,by omega,h.sorted,by omega⟩

theorem Piece.sub (h : Piece n a b) (hn : 1 ≤ n) : Ioc a b ⊆ central n := by
  rw [central_eq hn]
  exact Ioc_subset_Ioc h.left h.right

theorem Frame.both (hw : Frame n a b) (hp : p ∈ Ioc a b) :
    1 < p ∧ 1 < n-p := by
  have h1 := hw.ab
  have h2 := hw.upper
  have h3 := mem_Ioc.mp hp
  omega

theorem reflect (hw : Frame n a b) (f : ℕ → ℝ) :
    (∑ p ∈ Ioc a b, f (n-p)) = ∑ p ∈ Ioc (reverseCut n b) (reverseCut n a), f p := by
  have h1 := hw.upper
  have h2 := hw.sorted
  have h3 := hw.large
  have he : Ioc (reverseCut n b) (reverseCut n a) = (Ioc a b).image (fun p => n-p) := by
    ext p
    rw [mem_image,mem_Ioc,reverseCut,reverseCut]
    constructor
    · intro hp
      exact ⟨n-p,mem_Ioc.mpr (by omega),by omega⟩
    rintro ⟨q,hq,rfl⟩
    have := mem_Ioc.mp hq
    omega
  rw [he,sum_image]
  intro p hp q hq eh
  have hp' := mem_Ioc.mp hp
  have hq' := mem_Ioc.mp hq
  change n-p=n-q at eh
  omega

#print axioms central_eq
#print axioms Piece.back
#print axioms Piece.frame
#print axioms reflect

end ZwsAudit.Coupled
end
