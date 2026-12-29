import Residual
noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}

/-- A polynomial certificate. The cubic left after division by s is
a nonnegative square times s plus a positive quadratic. -/
lemma threshold_poly {s : ℝ} (hs : 0 ≤ s) :
    4 ≤ (70/16*s^2+s)^2+(2-70/16*s^2-5*s^2/32+s)^2 := by
  have q : 0 < 59485/2048*s^2-353177/16384*s+4 := by
    linarith only [sq_nonneg (951760*s-353177)]
  have c : 0 ≤ 40625/1024*s^3-5*s^2/16-129*s/8+4 := by
    linarith only [q,mul_nonneg hs (sq_nonneg (s-37/100))]
  linarith only [mul_nonneg hs c]

lemma threshold_one {x y s : ℝ} (hs : 0 ≤ s) (ht : s < 3/7)
    (hc : (x+s)^2+(y+s)^2 < 4) (hp : 2 < x+y+5*s^2/32) :
    70/16*s^2 < x := by
  let a := 70/16*s^2
  let b := 2-70/16*s^2-5*s^2/32
  have comp : a ≤ b := by unfold a b; nlinarith
  have bp : 0 ≤ b+s := by
    have ha : 0 ≤ a := by unfold a; positivity
    linarith
  have hsum : 0 ≤ x+y-(a+b) := by unfold a b;linarith
  by_contra! low
  have hlow : 0 ≤ a-x := sub_nonneg.mpr low
  have h := threshold_poly hs
  change 4 ≤ (a+s)^2+(b+s)^2 at h
  linarith only [hc,h,sq_nonneg (x-a),sq_nonneg (y-b),
    mul_nonneg hlow (sub_nonneg.mpr comp),mul_nonneg bp hsum]

theorem two_thresholds {x y s : ℝ} (hs : 0 ≤ s) (ht : s < 3/7)
    (hc : disk x y s < 4) (hp : 4 < x+y+5*s^2/32) :
    70/16*s^2 < x ∧ 2+70/16*s^2 < y := by
  unfold disk at hc
  have hx : x+s ≤ 2 := by nlinarith [sq_nonneg (max 0 (y+s-2))]
  have hy : 0 ≤ y+s-2 := by nlinarith
  rw [max_eq_right hy] at hc
  rw [show y+s-2=y-2+s by ring] at hc
  refine ⟨threshold_one hs ht hc (by linarith),?_⟩
  rw [add_comm] at hc
  have h := threshold_one hs ht hc (by linarith)
  linarith only [h]

lemma disk_rank_window (hd : 2 ≤ d) (U V : Tensor F d) (hu : U ≠ 0) (hv : V ≠ 0)
    (hne : U+V ≠ 0) (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖)
    (bad : disk (rate d (flatB U).rank) (rate d (flatD V).rank) (toll (U+V)) < 4) :
    (2*ratioSq (U+V))^70 < ((flatB U).rank:ℝ) ∧
      (d:ℝ)^2*(2*ratioSq (U+V))^70 < ((flatD V).rank:ℝ) := by
  have hn : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hx : (0:ℝ) < d := by positivity
  have res := disk_failure hd U V hu hne hp bad
  obtain ⟨h1,h2⟩ := two_thresholds (toll_nonneg _) res.gap bad res.trade
  have e : (2*ratioSq (U+V))^70 = (d:ℝ)^(70/16*toll (U+V)^2) := by
    rw [← tol_pow hd _ hp,← Real.rpow_mul_natCast hx.le]
    push_cast
    congr 1;ring
  rw [e,← rate_pow hd (wire_positive (wireB U) hu),
    ← rate_pow hd (wire_positive (wireD V) hv),← Real.rpow_two (d:ℝ),← Real.rpow_add hx]
  exact ⟨(Real.rpow_lt_rpow_left_iff hn).mpr h1,(Real.rpow_lt_rpow_left_iff hn).mpr h2⟩
end FourCycle
end
#print axioms FourCycle.disk_rank_window
