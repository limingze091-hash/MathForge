import Boundary
noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {a b c e : PlaneVec} {t : ℝ}

structure Remainder (U V : Tensor F d) : Prop where
  dimension : 2^87 < d
  overlap : (2*ratioSq (U+V))^87 < (d:ℝ)
  gap : toll (U+V) < 3/7
  energy : (2*ratioSq (U+V))^36*‖U+V‖^2 < ‖U‖^2+‖V‖^2
  angle : ⟪U,V⟫_ℝ < -(1-1/2^36:ℝ)*‖U‖*‖V‖
  trade : 4 < rate d (flatB U).rank + rate d (flatD V).rank + 5*toll (U+V)^2/32
  product : 3*(d:ℝ)^4 ≤ 16*ratioSq (U+V)^2*(flatB U).rank*(flatD V).rank

lemma angle_energy (U V : Tensor F d) {s : ℝ} (hs : 2 ≤ s)
    (he : s^36 * ‖U+V‖^2 < ‖U‖^2+‖V‖^2) :
    ⟪U,V⟫_ℝ < -(1-1/2^36:ℝ)*‖U‖*‖V‖ := by
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs 36)
    (sq_nonneg ‖U+V‖)).trans_lt he
  rw [norm_add_sq_real] at hh
  linarith only [hh,sq_nonneg (‖U‖-‖V‖)]

lemma failure_window (hd : 2 ≤ d) (ha : unitDir a) (hb : unitDir b)
    (hc : unitDir c) (he : unitDir e) (ht : 0 < t)
    (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (bad : ¬target72 t U V) : t < 3/7 ∧ Remainder U V := by
  have hn : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hx : (0:ℝ) < d := by positivity
  have hp : 0 < ‖⟪cycle F d,U+V⟫_F‖ := by
    by_contra! h
    apply bad
    unfold target72
    rw [le_antisymm h (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)]
    positivity
  have fail := failure_is_extreme hd ha hb hc he ht U V hne hB hD bad
  have hr := wire_positive (wireB U) fail.left_ne
  have hm := wire_positive (wireD V) fail.right_ne
  have hu := rate_pos hd hr
  have circ := disk_of_placement hd ha hb hc he ht hr hm hB hD
  have pay : 2*ratioSq (U+V) < (d:ℝ)^(t^2/16) :=
    lt_of_not_ge (fun h => bad ((target_iff_power hd U V hp).mpr h))
  have small : rate d (flatB U).rank+t ≤ 2 := by
    unfold rate
    linarith only [hB hr,(max_lengths ha hb hc he).1]
  have cap := rate_obstruction hd U V fail.left_ne fail.right_ne hp ht.le small pay.le
  have ht3 := gap_narrow hu ht.le circ cap
  have st : toll (U+V) < t := lt_of_not_ge
    (fun h => bad ((target_iff_toll hd ht U V hp).mpr h))
  have s2 : 2 ≤ 2*ratioSq (U+V) := by linarith [ratio_one _ hp]
  have pos : 0 ≤ 2*ratioSq (U+V) := by linarith
  have ov : (2*ratioSq (U+V))^87 < (d:ℝ) := by
    have h := pow_lt_pow_left₀ pay pos (by decide : (87:ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast hx.le] at h
    apply h.trans_le
    nth_rw 2 [← Real.rpow_one (d:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    push_cast
    nlinarith only [ht,ht3]
  have dim : 2^87 < d := by
    exact_mod_cast (pow_le_pow_left₀ (by norm_num) s2 87).trans_lt ov
  have energy : (2*ratioSq (U+V))^36*‖U+V‖^2 < ‖U‖^2+‖V‖^2 := by
    have h := pow_le_pow_left₀ pos pay.le 36
    rw [← Real.rpow_mul_natCast hx.le] at h
    apply lt_of_le_of_lt _ fail.energy
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply h.trans
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    push_cast
    nlinarith only [ht,ht3]
  have prod : 2*ratioSq (U+V)*(flatB U).rank ≤ (d:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_right pay.le (Nat.cast_nonneg _)).trans
    rw [← rate_pow hd hr,← Real.rpow_add hx,← Real.rpow_two (d:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    nlinarith only [ht,ht3,small]
  exact ⟨ht3,dim,ov,st.trans ht3,energy,angle_energy U V s2 energy,
    rate_obstruction hd U V fail.left_ne fail.right_ne hp (toll_nonneg _)
      (by linarith only [st,small]) (tol_pow hd _ hp).ge,
    compression_product (by omega) U V fail.left_ne hp prod⟩

theorem disk_failure (hd : 2 ≤ d) (U V : Tensor F d) (hu : U ≠ 0)
    (hne : U+V ≠ 0) (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖)
    (bad : disk (rate d (flatB U).rank) (rate d (flatD V).rank) (toll (U+V)) < 4) :
    Remainder U V := by
  obtain ⟨s,hs,a,b,c,e,ha,hb,hc,he,ub,ud⟩ :=
    inside_placement (rate_pos hd (wire_positive (wireB U) hu)) (toll_nonneg _) bad
  have hs0 := lt_of_le_of_lt (toll_nonneg _) hs
  have hB : hasGap d (flatB U).rank (length2D (b-e)) s := by
    intro _;unfold rate at ub;linarith only [ub]
  have hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) s := by
    intro _;unfold rate at ud;linarith only [ud]
  exact (failure_window hd ha hb hc he hs0 U V hne hB hD
    (fun h => hs.not_ge ((target_iff_toll hd hs0 U V hp).mp h))).2

end FourCycle
end
#print axioms FourCycle.disk_failure
