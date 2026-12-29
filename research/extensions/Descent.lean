import Improve
noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {a b c e : PlaneVec}

lemma gap_double (hd : 2 ≤ d) {r q : ℕ} {L t : ℝ} (h : hasGap d r L t)
    (hq : q ≤ 2*r) : hasGap d q L (t-Real.log 2/Real.log d) := by
  intro pos
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hlog := Real.log_pos hd'
  have hr : 0 < r := by omega
  have e := Real.log_le_log (by exact_mod_cast pos : 0 < (q:ℝ))
    (by exact_mod_cast hq : (q:ℝ) ≤ 2*(r:ℝ))
  rw [Real.log_mul (by norm_num) (by positivity)] at e
  have z := div_le_div_of_nonneg_right e hlog.le
  rw [add_div] at z
  linarith only [z,h hr]

lemma pay_double (hd : 2 ≤ d) {t R Q : ℝ} (ht : 0 < t) (hu : t < 3/7)
    (hR : 13/12 ≤ R) (hQ : 2*Q ≤ R+1)
    (bad : 2*R < (d:ℝ)^(t^2/16)) :
    0 < t-Real.log 2/Real.log d ∧
    2*Q < (d:ℝ)^((t-Real.log 2/Real.log d)^2/16) := by
  have hn : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hx : (0:ℝ) < d := by positivity
  have hl := Real.log_pos hn
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hR' : 0 < R := by linarith
  have h := Real.log_lt_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) < (26/25)^18 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  have gap := Real.log_lt_log (show (0:ℝ) < 2 by norm_num)
    (lt_of_le_of_lt (show 2 ≤ 2*R by linarith) bad)
  rw [Real.log_rpow hx] at gap
  constructor
  · rw [sub_pos,div_lt_iff₀ hl]
    apply gap.trans_le
    exact mul_le_mul_of_nonneg_right (by nlinarith) hl.le
  · let l := Real.log 2/Real.log d
    have e : l * Real.log d = Real.log 2 := div_mul_cancel₀ _ hl.ne'
    have diff : t^2/16*Real.log d ≤ Real.log (26/25)+ (t-l)^2/16*Real.log d := by
      have g : t*Real.log 2 ≤ (3/7)*Real.log 2 := mul_le_mul_of_nonneg_right hu.le h2.le
      linarith only [h,h2,g,congrArg (fun z : ℝ => t*z) e,mul_nonneg (sq_nonneg l) hl.le]
    have h1 : (d:ℝ)^(t^2/16) ≤ 26/25*(d:ℝ)^((t-l)^2/16) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
        (by positivity),Real.log_rpow hx,Real.log_rpow hx]
      exact diff
    change 2*Q < (d:ℝ)^((t-l)^2/16)
    linarith only [hR,hQ,bad,h1]

lemma count_drop {R Q : ℝ} (hR : 13/12 ≤ R) (hQ : 2*Q ≤ R+1) (hq : 1 ≤ Q) :
    ⌊24*Q⌋₊ < ⌊24*R⌋₊ := by
  apply (Nat.floor_lt (by linarith : 0 ≤ 24*Q)).mpr
  linarith only [hR,hQ,Nat.lt_floor_add_one (24*R)]

def Violates (a b c e : PlaneVec) (t : ℝ) (U V : Tensor F d) : Prop :=
  0 < t ∧ U+V ≠ 0 ∧ hasGap d (flatB U).rank (length2D (b-e)) t ∧
  hasGap d (flatD V).rank (length2D (a+b+c+e)) t ∧ ¬target72 t U V

lemma positive_bad {t : ℝ} (U V : Tensor F d) (bad : ¬target72 t U V) :
    0 < ‖⟪cycle F d,U+V⟫_F‖ := by
  by_contra! h
  apply bad
  unfold target72
  rw [le_antisymm h (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem descend (hd : 2 ≤ d) (ha : unitDir a) (hb : unitDir b)
    (hc : unitDir c) (he : unitDir e) {t : ℝ} (U V : Tensor F d)
    (bad : Violates a b c e t U V) (hr : 13/12 ≤ ratioSq (U+V)) :
    ∃ s : ℝ, ∃ U' V' : Tensor F d, Violates a b c e s U' V' ∧
       ⌊24*ratioSq (U'+V')⌋₊ < ⌊24*ratioSq (U+V)⌋₊ := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨ht,hne,hB,hD,hf⟩ := bad
  have hp := positive_bad U V hf
  have narrow := (failure_window hd ha hb hc he ht U V hne hB hD hf).1
  obtain ⟨U',V',hu,hv,hp',hq⟩ := improve U V hp
  have pay : 2*ratioSq (U+V) < (d:ℝ)^(t^2/16) :=
    lt_of_not_ge (fun h => hf ((target_iff_power hd U V hp).mpr h))
  obtain ⟨hs,hless⟩ := pay_double hd ht narrow hr hq pay
  refine ⟨_,U',V',⟨hs,?_,gap_double hd hB hu,gap_double hd hD hv,?_⟩,
    count_drop hr hq (ratio_one _ hp')⟩
  · intro h;rw [h,inner_zero_right,norm_zero] at hp';exact hp'.false
  · exact fun h => hless.not_ge ((target_iff_power hd U' V' hp').mp h)

/-- Any failure produces one at the same dimension and placement
with squared cosine strictly greater than 12/13. -/
theorem high_overlap (hd : 2 ≤ d) (ha : unitDir a) (hb : unitDir b)
    (hc : unitDir c) (he : unitDir e) {t : ℝ} (U V : Tensor F d)
    (bad : Violates a b c e t U V) :
    ∃ s : ℝ, ∃ U' V' : Tensor F d, Violates a b c e s U' V' ∧
       ratioSq (U'+V') < 13/12 := by
  classical
  let Q (n : ℕ) := ∃ s : ℝ, ∃ A B : Tensor F d, Violates a b c e s A B ∧
    ⌊24*ratioSq (A+B)⌋₊ = n
  have ex : ∃ n, Q n := ⟨_,t,U,V,bad,rfl⟩
  obtain ⟨s,A,B,h,hnum⟩ := Nat.find_spec ex
  refine ⟨s,A,B,h,?_⟩
  by_contra! hR
  obtain ⟨s',A',B',h',drop⟩ := descend hd ha hb hc he A B h hR
  rw [hnum] at drop
  exact Nat.find_min ex drop ⟨s',A',B',h',rfl⟩
end FourCycle
end
#print axioms FourCycle.high_overlap
