import ZwsCheckTuneLog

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

def loss (n Q a b : ℕ) (ε : ℝ) :=
  (n:ℝ)^ε * (√(n:ℝ) * Q + length a b / Q)

lemma reduce_bill (hc : 0 < C) (hk : 0 < Z) (hv : ((8*Q:ℕ):ℝ) ≤ √(n:ℝ))
    (h1 : 2500 * (8*C+16) * envelope n ^ 6 ≤ (n:ℝ)^ε)
    (h2 : 2500 * Z * envelope n ^ 2 ≤ (n:ℝ)^(ε/2:ℝ)) (a b : ℕ) :
    fee n * bill n a b Q C (Z * (n:ℝ)^(ε/2:ℝ)/Q) ≤ loss n Q a b ε := by
  have ht : 0 ≤ length a b := by unfold length; positivity
  rw [bill,loss,mul_add (fee n),mul_add ((n:ℝ)^ε)]
  apply add_le_add
  · refine (mul_le_mul (fee_bound n) (add_le_add (ap_first hc.le Q n) (crt_first hv))
      (by unfold apErr; positivity) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ √(n:ℝ) * Q))
    ring
  refine (mul_le_mul_of_nonneg_right (fee_bound n) (by positivity)).trans ?_
  calc
    _ = (2500 * Z * envelope n ^ 2) * (n:ℝ)^(ε/2:ℝ) * (length a b / Q) := by ring
    _ ≤ (n:ℝ)^(ε/2:ℝ) * (n:ℝ)^(ε/2:ℝ) * (length a b / Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    _ = _ := by
      rw [← sq,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num

def permitted (n Q : ℕ) := 1 ≤ Q ∧ ((8*Q:ℕ):ℝ) ≤ √(n:ℝ)

theorem set_up (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q →
      ∃ C T : ℝ, Ready n Q C T ∧ ∀ a b, fee n * bill n a b Q C T ≤ loss n Q a b ε := by
  obtain ⟨C,hC,h⟩ := aprime g
  have he' : 0 < ε/2 := by positivity
  obtain ⟨Z,hZ,hz⟩ := series_bound he'
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8),
    env_small 6 (by positivity : (0:ℝ) ≤ 2500*(8*C+16)) he,
    env_small 2 (by positivity : (0:ℝ) ≤ 2500*Z) he'] with n hn hl ha hb ev Q hq
  have h0 := hq.1
  refine ⟨C,Z * (n:ℝ)^(ε/2:ℝ)/Q,
    ⟨hn,hl,h0,hq.2,⟨hC,h⟩,by positivity,?_⟩,reduce_bill hC hZ hq.2 ha hb⟩
  intro X hx hu
  have hw := (full n).frame hn hl
  have hq' : 8*Q ≤ start n := by exact_mod_cast hq.2.trans hw.root
  have hxn := hu.trans (hq'.trans (hw.sorted.trans hw.ab.2.2))
  exact (le_div_iff₀ (by positivity : (0:ℝ)<Q)).mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (abs_nonneg _)).trans
      (hz (by omega) ev (h0.trans hx) hxn))

theorem uniform (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q → ∀ a b, Piece n a b →
    |exactPairs n a b - signed n a b Q| ≤ loss n Q a b ε := by
  filter_upwards [set_up g he] with n h ev Q hq a b hw
  obtain ⟨_,_,hr,hu⟩ := h ev Q hq
  exact (hr.compare hw).trans (hu a b)

#print axioms reduce_bill
#print axioms set_up
#print axioms uniform

end ZwsAudit.Tune
end
