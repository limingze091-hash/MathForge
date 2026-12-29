import Slice
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F I B C : Type} [RCLike F] [Fintype I] [Fintype B] [Fintype C]
theorem sparse_frame (T : I → B → C → F) {a : ℝ}
    (h : ∀ i i' b c, T i b c ≠ 0 → T i' b c ≠ 0 → i=i')
    (e : ∀ i, ∑ b, ∑ c, ‖T i b c‖^2 = a) : frame T a := by
  classical
  intro v
  have hi (j : B × C) : ‖⟪v,fibers T j⟫_F‖^2 =
      ∑ i, ‖T i j.1 j.2‖^2 * ‖v i‖^2 := by
    rw [PiLp.inner_apply]
    change ‖∑ i, ⟪v i,T i j.1 j.2⟫_F‖^2 = _
    by_cases hn : ∃ i, T i j.1 j.2 ≠ 0
    · obtain ⟨i,hi⟩ := hn
      have hz (i' : I) (_ : i' ∈ univ) (ne : i' ≠ i) : T i' j.1 j.2 = 0 := by
        by_contra hh;exact ne (h _ _ _ _ hh hi)
      rw [sum_eq_single_of_mem i (mem_univ _) (fun i' hm he => by rw [hz i' hm he,inner_zero_right]),
        sum_eq_single_of_mem i (mem_univ _) (fun i' hm he => by simp [hz i' hm he])]
      simp only [RCLike.inner_apply,norm_mul,RCLike.norm_conj,mul_pow]
    · push Not at hn
      simp [hn]
  simp only [hi]
  rw [sum_comm, EuclideanSpace.norm_sq_eq,mul_sum]
  refine le_of_eq (sum_congr rfl (fun i _ => ?_))
  rw [← sum_mul,Fintype.sum_prod_type,e]
end FourCycle
end
