import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F I J K B C : Type} [RCLike F] [Fintype I] [Fintype J] [Fintype K]
  [Fintype B] [Fintype C]

abbrev Vec (F I : Type) [RCLike F] := EuclideanSpace F I
def vec (f : I → F) : Vec F I := WithLp.toLp 2 f

lemma frame_cs (T Z : J → Vec F I) (S : Submodule F (Vec F I)) (a : ℝ)
    (hT : ∀ v : Vec F I, ∑ j, ‖⟪v,T j⟫_F‖^2 ≤ a*‖v‖^2)
    (hZ : ∀ j, Z j ∈ S) :
    ‖∑ j, ⟪T j,Z j⟫_F‖^2 ≤ (Module.finrank F S : ℝ)*a * ∑ j, ‖Z j‖^2 := by
  let p := S.orthogonalProjection
  let b := stdOrthonormalBasis F S
  have energy : ∑ j, ‖p (T j)‖^2 ≤ (Module.finrank F S : ℝ)*a := by
    simp_rw [← b.sum_sq_norm_inner_right]
    rw [sum_comm]
    have hi (i) : ∑ j, ‖⟪b i,p (T j)⟫_F‖^2 ≤ a := by
      simp only [p,Submodule.inner_orthogonalProjection_eq_of_mem_left]
      have h := hT (b i).val
      change _ ≤ a * ‖b i‖^2 at h
      rwa [b.orthonormal.1 i,one_pow,mul_one] at h
    exact (sum_le_sum (fun i _ => hi i)).trans_eq (by simp)
  have hz (j) : ‖⟪T j,Z j⟫_F‖ ≤ ‖p (T j)‖ * ‖Z j‖ := by
    let u : S := ⟨Z j,hZ j⟩
    have e := Submodule.inner_orthogonalProjection_eq_of_mem_right u (T j)
    change ⟪p (T j),u⟫_F = ⟪T j,Z j⟫_F at e
    rw [← e]
    exact norm_inner_le_norm (𝕜:=F) (p (T j)) u
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum (fun j _ => hz j))) 2).trans
  exact (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖p (T j)‖) (fun j => ‖Z j‖)).trans
    (mul_le_mul_of_nonneg_right energy (sum_nonneg fun _ _ => sq_nonneg _))

def fibers (T : I → B → C → F) (j : B × C) : Vec F I :=
  vec (fun i => T i j.1 j.2)
def rev3 (T : I → B → C → F) (b : B) (i : I) (c : C) := T i b c
def power3 (T : I → B → C → F) : ℝ := ∑ i, ∑ b, ∑ c, ‖T i b c‖^2
def cross3 (T Z : I → B → C → F) : F := ∑ i, ∑ b, ∑ c, ⟪T i b c,Z i b c⟫_F
def frame (T : I → B → C → F) (a : ℝ) : Prop :=
  ∀ v : Vec F I, ∑ j, ‖⟪v,fibers T j⟫_F‖^2 ≤ a*‖v‖^2

lemma power3_rev (T : I → B → C → F) : power3 (rev3 T) = power3 T := by
  unfold power3 rev3;rw [sum_comm]
lemma cross3_rev (T Z : I → B → C → F) : cross3 (rev3 T) (rev3 Z) = cross3 T Z := by
  unfold cross3 rev3;rw [sum_comm]
lemma power_fib (T : I → B → C → F) : (∑ j, ‖fibers T j‖^2) = power3 T := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type];rfl
lemma cross_fib (T Z : I → B → C → F) :
    (∑ j, ⟪fibers T j,fibers Z j⟫_F) = cross3 T Z := by
  simp only [PiLp.inner_apply]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type];rfl

lemma fiber_bound (T Z : I → B → C → F) (w : K → Vec F I) {a : ℝ}
    (ha : 0 ≤ a) (ht : frame T a)
    (hz : ∀ j, fibers Z j ∈ Submodule.span F (Set.range w)) :
    ‖cross3 T Z‖^2 ≤ (Fintype.card K:ℝ)*a*power3 Z := by
  have h := frame_cs (fibers T) (fibers Z) _ a ht hz
  rw [cross_fib] at h
  rw [← power_fib]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (finrank_range_le_card (R:=F) w)) ha)
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma scalar_split {x y a b c d : ℝ} (hx : x^2 ≤ a*c) (hy : y^2 ≤ b*d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (x+y)^2 ≤ (a+b)*(c+d) := by
  have h : (2*x*y)^2 ≤ (a*d+b*c)^2 := by
    nlinarith only [mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hc),sq_nonneg (a*d-b*c)]
  have h' := le_of_sq_le_sq h (by positivity)
  linarith

variable {L : Type} [Fintype L]

/-- A sum of two slice families can have arbitrary cancellation.
Projecting on the first support leaves the other family stable. -/
theorem slice_split (T X : I → B → C → F) (v : K → Vec F I) (w : L → Vec F B)
    (s : K → B → C → F) (t : L → I → C → F)
    (hX : ∀ i j c, X i j c = (∑ k, s k j c * v k i) + ∑ l, w l j * t l i c)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : frame T a) (ht' : frame (rev3 T) b) :
    ‖cross3 T X‖^2 ≤ ((Fintype.card K:ℝ)*a+(Fintype.card L:ℝ)*b)*power3 X := by
  let S := Submodule.span F (Set.range v)
  let Y : I → B → C → F := fun i j c => S.starProjection (fibers X (j,c)) i
  let Z : I → B → C → F := fun i j c => Sᗮ.starProjection (fibers X (j,c)) i
  have py : ∀ j, fibers Y j ∈ S := fun j => (S.orthogonalProjection (fibers X j)).property
  have vz (k : K) : Sᗮ.starProjection (v k) = 0 := by
    have hm : v k ∈ S := Submodule.subset_span (Set.mem_range_self k)
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr hm,sub_self]
  have pz : ∀ j, fibers (rev3 Z) j ∈ Submodule.span F (Set.range w) := by
    rintro ⟨i,c⟩
    let u (l : L) := vec (fun i => t l i c)
    have e (j : B) : fibers X (j,c) =
        (∑ k, s k j c • v k) + ∑ l, w l j • u l := by
      ext x
      have es (f : K → Vec F I) : (∑ k, f k) x = ∑ k, f k x :=
        map_sum (PiLp.proj (𝕜:=F) 2 (fun _ : I => F) x) f univ
      have et (f : L → Vec F I) : (∑ l, f l) x = ∑ l, f l x :=
        map_sum (PiLp.proj (𝕜:=F) 2 (fun _ : I => F) x) f univ
      rw [PiLp.add_apply,es,et]
      exact hX x j c
    have ee : fibers (rev3 Z) (i,c) = ∑ l, (Sᗮ.starProjection (u l) i) • w l := by
      ext j
      change Sᗮ.starProjection (fibers X (j,c)) i = _
      rw [e,map_add,map_sum,map_sum]
      have es (f : L → Vec F I) : (∑ l, f l) i = ∑ l, f l i :=
        map_sum (PiLp.proj (𝕜:=F) 2 (fun _ : I => F) i) f univ
      have et (f : L → Vec F B) : (∑ l, f l) j = ∑ l, f l j :=
        map_sum (PiLp.proj (𝕜:=F) 2 (fun _ : B => F) j) f univ
      simp only [map_smul,vz,smul_zero,sum_const_zero,zero_add,es,et,PiLp.smul_apply,
        smul_eq_mul,mul_comm]
    rw [ee]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self l))
  have ey := fiber_bound T Y v ha ht py
  have ez := fiber_bound (rev3 T) (rev3 Z) w hb ht' pz
  rw [cross3_rev,power3_rev] at ez
  have e1 : power3 X = power3 Y + power3 Z := by
    rw [← power_fib,← power_fib,← power_fib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => Submodule.norm_sq_eq_add_norm_sq_projection (fibers X j) S
  have e2 : cross3 T X = cross3 T Y + cross3 T Z := by
    rw [← cross_fib,← cross_fib,← cross_fib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← inner_add_right]
    change _ = ⟪_,S.starProjection (fibers X j)+Sᗮ.starProjection (fibers X j)⟫_F
    rw [Submodule.starProjection_orthogonal_val,add_sub_cancel]
  have pos (A : I → B → C → F) : 0 ≤ power3 A :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [e1,e2]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (scalar_split ey ez (by positivity) (by positivity) (pos Y) (pos Z))
end FourCycle
end
