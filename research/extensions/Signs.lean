import Directional72
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}
abbrev Signs (d : ℕ) := Fin d → Bool

lemma sign_real (s : Signs d) (i : Fin d) :
    (starRingEnd F) (signAt F s i) = signAt F s i := by
  unfold signAt; split <;> simp

lemma signed_pair (x y : Fin d → F) :
    ∑ s : Signs d, ⟪∑ i, signAt F s i * x i,∑ i, signAt F s i * y i⟫_F =
      (Fintype.card (Signs d):F) * ∑ i, ⟪x i,y i⟫_F := by
  simp only [sum_inner,inner_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single i]
  · have eq (s : Signs d) :
        ⟪signAt F s i*x i,signAt F s i*y i⟫_F = ⟪x i,y i⟫_F := by
      simp only [RCLike.inner_apply,map_mul,sign_real]
      rw [show signAt F s i*y i*(signAt F s i*(starRingEnd F) (x i)) =
        signAt F s i * signAt F s i * (y i * (starRingEnd F) (x i)) by ring, sign_sq, one_mul]
    simp only [eq,sum_const,card_univ,nsmul_eq_mul]
  · intro j _ h
    apply Eq.trans _ (cancel_sign i j h.symm ⟪x j,y i⟫_F)
    apply sum_congr rfl
    intro s _
    simp only [RCLike.inner_apply,map_mul,sign_real]
    ring
  · simp

lemma signed_energy (x : Fin d → F) :
    ∑ s : Signs d, ‖∑ i, signAt F s i * x i‖^2 =
      (Fintype.card (Signs d):ℝ) * ∑ i, ‖x i‖^2 := by
  apply RCLike.ofReal_injective (K:=F)
  simp only [RCLike.ofReal_sum,RCLike.ofReal_mul,RCLike.ofReal_pow,RCLike.ofReal_natCast,
    ← inner_self_eq_norm_sq_to_K]
  exact signed_pair x x
end FourCycle
end
