import ZwsCheckCubeAverage

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter (lights product bad Four light_primes product_dvd product_pos includes product_four four_cases coprime_here ticket)
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cut (n : ℕ) (α _β : ℝ) (d : ℕ) := profile (α+2*gap-coordinate n d)
def psi (n : ℕ) (α β : ℝ) (m : ℕ) :=
  ∑ d ∈ m.divisors, mob d * cut n α β d
def price (n r : ℕ) (α β : ℝ) :=
  log n * ∑ p ∈ samples (n/2) (5*n/8), logWeight p *
    (if r ∣ n-p then psi n α β (n-p) else 0)

lemma cut_range (n d : ℕ) (_hh : α + 4*gap = β) : 0 ≤ cut n α β d ∧ cut n α β d ≤ 1 :=
  ⟨profile_nn _,(le_abs_self _).trans (profile_bound _)⟩

lemma cut_high (_hh : α + 4*gap = β) (hd : coordinate n d ≤ α) : cut n α β d = 1 := by
  have hg := Shell.gap_pos
  refine twice_identity _ fun t ht => ?_
  rw [clip,max_eq_right (by linarith only [hd,ht.1,hg]),max_eq_right (by linarith only [hd,ht.1]),
    div_eq_iff (by positivity)]
  ring

lemma cut_low (hh : α + 4*gap = β) (hd : β ≤ coordinate n d) : cut n α β d = 0 := by
  have hg := Shell.gap_pos
  refine twice_identity _ fun t ht => ?_
  rw [clip,max_eq_left (by linarith only [hd,ht.2,hh]),max_eq_left (by linarith only [hd,ht.2,hh,hg])]
  simp

lemma cut_one (n : ℕ) (ha : 0 ≤ α) (hh : α + 4*gap = β) : cut n α β 1 = 1 :=
  cut_high hh (by simpa [coordinate] using ha)

lemma slope (hl : 0 < log n) (hq : q.Prime) (ht : t.Prime) (_hh : α + 4*gap = β) :
    cut n α β t - cut n α β (q*t) ≤ coordinate n q / gap := by
  have hq0 : 0 ≤ coordinate n q := div_nonneg (Real.log_natCast_nonneg q) hl.le
  rw [cut,cut,coord_mul n hq.pos ht.pos,
    show α+2*gap-(coordinate n q+coordinate n t) = α+2*gap-coordinate n t-coordinate n q by ring]
  exact (abs_le.mp (profile_edge _ _ hq0)).2

#print axioms cut_range
#print axioms cut_high
#print axioms cut_low
#print axioms slope

end ZwsAudit.Cube
end
