import ZwsCheckQuintForm

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma shift (f : ℕ → ℝ) (a k : ℕ) :
    (∑ p ∈ Ioc a (a+k), f p) = ∑ i ∈ range k, f (a+1+i) := by
  have e : Ioc a (a+k) = (range k).image (fun i => a+1+i) := by
    ext p
    rw [mem_Ioc,mem_image]
    constructor
    · intro ⟨h₁,h₂⟩
      exact ⟨p-a-1,mem_range.mpr (by omega),by omega⟩
    rintro ⟨i,h,rfl⟩
    have := mem_range.mp h
    omega
  rw [e,sum_image (by intro i _ j _ h;exact Nat.add_left_cancel h)]

lemma first_bound {f w : ℕ → ℝ} (ha : a ≤ b) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hp : ∀ j : ℕ, a ≤ j → j ≤ b → (∑ p ∈ Ioc a j, f p) ≤ C) :
    (∑ p ∈ Ioc a b, f p * w p) ≤ C * w (a+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [shift]
  have h : Antitone (fun i => w (a+1+i)) := fun _ _ he => hw (Nat.add_le_add_left he _)
  simpa only [add_zero] using Divisor.finite_abel (m:=k) (b₁:=fun i => f (a+1+i)) (C:=C)
    h (hn _) (fun i hi => (shift f a i) ▸ hp (a+i) (by omega) (by omega))

lemma abel {f w : ℕ → ℝ} (ha : a ≤ b) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hp : ∀ j : ℕ, a ≤ j → j ≤ b → |∑ p ∈ Ioc a j, f p| ≤ C) :
    |∑ p ∈ Ioc a b, f p * w p| ≤ C * w (a+1) := by
  have hu := first_bound ha hw hn (f:=f) (C:=C) fun j h1 h2 => (abs_le.mp (hp j h1 h2)).2
  have hl : ∀ j : ℕ, a ≤ j → j ≤ b → (∑ p ∈ Ioc a j, -f p) ≤ C := by
    intro j h1 h2
    rw [sum_neg_distrib]
    exact neg_le.mp (abs_le.mp (hp j h1 h2)).1
  have hv := first_bound ha hw hn hl
  simp only [neg_mul,sum_neg_distrib] at hv
  exact abs_le.mpr ⟨neg_le.mp hv,hu⟩

def sample (n d p : ℕ) := if p.Prime ∧ d ∣ n-p then logWeight p else 0

def residual (n d p : ℕ) := sample n d p - localMass n d

lemma first_rows (ha : a ≤ j) (n d : ℕ) :
    ∑ p ∈ Ioc a j, residual n d p = billRow n a j d := by
  simp only [residual,sample,billRow,AP,samples,filter_filter,sum_sub_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub ha,expected]

#print axioms abel
#print axioms first_rows

end ZwsAudit.Quint
end
