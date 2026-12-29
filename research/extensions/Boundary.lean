import Optimize
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}

lemma rate_pow (hd : 2 ≤ d) {r : ℕ} (hr : 0 < r) :
    (d:ℝ)^(rate d r) = (r:ℝ) := by
  have hn : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  rw [rate, Real.rpow_def_of_pos (by positivity),mul_div_cancel₀ _ (Real.log_pos hn).ne',
    Real.exp_log (by positivity)]

lemma tol_pow (hd : 2 ≤ d) (Y : Tensor F d)
    (hp : 0 < ‖⟪cycle F d,Y⟫_F‖) :
    (d:ℝ)^(toll Y^2/16) = 2*ratioSq Y := by
  have hn : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hr := ratio_one Y hp
  have hl := Real.log_nonneg (show 1 ≤ 2*ratioSq Y by linarith)
  have h := Real.log_pos hn
  rw [toll, Real.sq_sqrt (by positivity),Real.rpow_def_of_pos (by positivity)]
  rw [show Real.log d*(16*Real.log (2*ratioSq Y)/Real.log d/16) = Real.log (2*ratioSq Y)
    by field_simp,Real.exp_log (by positivity)]

lemma squeeze_product {r m R D : ℝ} (h : 3*D^4 ≤ 16*R^2*r*m) (hD : 0 < D)
    (hr : 0 < r) (hm : 0 < m) (hR : 1 ≤ R) :
    D^8 < (2*R)^5*(r*m)^2 := by
  have ht : 0 < R^4*r^2*m^2 := by positivity
  have g := mul_le_mul_of_nonneg_right hR ht.le
  have h' := pow_le_pow_left₀ (by positivity) h 2
  linarith only [g,ht,h']

/-- Any toll or directional gap with a small first budget must clear
a quantitative obstruction depending only on the two ranks. -/
theorem rate_obstruction (hd : 2 ≤ d) (U V : Tensor F d) (hu : U ≠ 0) (hv : V ≠ 0)
    (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) {s : ℝ}
    (hs : 0 ≤ s) (hs' : rate d (flatB U).rank+s ≤ 2)
    (pay : 2*ratioSq (U+V) ≤ (d:ℝ)^(s^2/16)) :
    4 < rate d (flatB U).rank + rate d (flatD V).rank + 5*s^2/32 := by
  have hn : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hx : (0:ℝ) < d := by positivity
  have hr := wire_positive (wireB U) hu
  have hm := wire_positive (wireD V) hv
  have hs2 : s ≤ 2 := by linarith [rate_pos hd hr]
  have a : 2*ratioSq (U+V)*(flatB U).rank ≤ (d:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg _)).trans
    rw [← rate_pow hd hr,← Real.rpow_add hx,← Real.rpow_two (d:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    nlinarith
  have h := squeeze_product (compression_product (by omega) U V hu hp a) hx
    (by positivity) (by positivity) (ratio_one _ hp)
  have h1 := h.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [ratio_one _ hp]) pay 5) (sq_nonneg _))
  rw [← rate_pow hd hr,← rate_pow hd hm,← Real.rpow_add hx,
    ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,
    ← Real.rpow_natCast] at h1
  have h2 := (Real.rpow_lt_rpow_left_iff hn).mp h1
  push_cast at h2
  linarith only [h2]

lemma gap_narrow {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (circ : disk x y s ≤ 4) (prod : 4 < x+y+5*s^2/32) : s < 3/7 := by
  unfold disk at circ
  let z := max 0 (y+s-2)
  have hz : 0 ≤ z := le_max_left _ _
  have hy : y+s-2 ≤ z := le_max_right _ _
  have hsq : (x+s+z)^2 ≤ 8 := by linarith only [circ,sq_nonneg (x+s-z)]
  have lin : x+s+z < 282843/100000 := by
    by_contra! h; nlinarith only [hsq,h]
  have hs' : s ≤ 2 := by nlinarith [sq_nonneg z]
  by_contra! low
  have h := mul_nonneg (sub_nonneg.mpr low)
    (show 0 ≤ 2-5/32*(s+3/7) by linarith)
  linarith only [h,prod,lin,hy]
end FourCycle
end
#print axioms FourCycle.rate_obstruction
