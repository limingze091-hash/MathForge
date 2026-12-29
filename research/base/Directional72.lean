/- MathForge | The equal four-cycle | Lean 4.24.0
Full Directional72 is derived from FixedAccuracy. The latter is external.
The core equivalence and the restricted cases are unconditional.
Generated from the module sources by assemble.py. -/

/- ===== FourCycle.lean ===== -/
/-
MathForge | Equal four-cycle, adjacent budget exponents 1 and 1.
The open statement is a definition, not a theorem.
No axiom or proof of the ATG correlation theorem is appended to this file.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FourCycle
open scoped InnerProductSpace
open Real
abbrev Vertex (d : ℕ) := Fin d × Fin d
abbrev Side (d : ℕ) := Vertex d × Vertex d
abbrev Index (d : ℕ) := Side d × Side d
abbrev Tensor (F : Type) [RCLike F] (d : ℕ) := EuclideanSpace F (Index d)
variable {F : Type} [RCLike F] {d : ℕ}

/-- The four vertex arguments on the support are (i,j),(j,k),(k,l),(l,i).
The default norm is the Frobenius norm, via EuclideanSpace. -/
def cycle (F : Type) [RCLike F] (d : ℕ) : Tensor F d :=
  WithLp.toLp 2 (fun p : Index d =>
    if p.1.1.2 = p.1.2.1 ∧ p.1.2.2 = p.2.1.1 ∧
       p.2.1.2 = p.2.2.1 ∧ p.2.2.2 = p.1.1.1 then (1:F) else 0)

def flatA (X : Tensor F d) : Matrix (Side d) (Side d) F :=
  fun r c => X (r,c)
def flatB (X : Tensor F d) : Matrix (Side d) (Side d) F :=
  fun r c => X ((r.1,c.1),(c.2,r.2))
def flatD (X : Tensor F d) : Matrix (Side d) (Side d) F :=
  fun r c => X ((r.1,c.1),(r.2,c.2))

/-- Fixed label size d on all four edges. The common slack implements o(1)
by taking every positive slack, then all sufficiently large integer d. -/
def feasible11 (F : Type) [RCLike F] (ε c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
  ∃ A B D : Tensor F d,
    ((flatA A).rank:ℝ) ≤ (d:ℝ) ^ ((1:ℝ)+t) ∧
    ((flatB B).rank:ℝ) ≤ (d:ℝ) ^ ((1:ℝ)+t) ∧
    ((flatD D).rank:ℝ) ≤ (d:ℝ) ^ (c+t) ∧
    ‖cycle F d - (A+B+D)‖ ≤ ε * ‖cycle F d‖

/-- The unresolved test (negating feasibility is the predicted outcome). -/
def predictedAt36 (F : Type) [RCLike F] (ε : ℝ) : Prop :=
  ¬ feasible11 F ε (18/5)

/-- Only the (a,b)=(1,1), equal-size slice. No proof is claimed. -/
def conjectureSlice (F : Type) [RCLike F] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ c : ℝ, 0 ≤ c →
    (feasible11 F ε c ↔ 2 + √3 ≤ c)

/-- The diagonal flattening of the target sends (i,j,k,l) to (j,k,l,i). -/
theorem diagonal_entry (i j k l a b c e : Fin d) :
    flatD (cycle F d) ((i,j),(k,l)) ((a,b),(c,e)) =
    if ((a,b),(c,e)) = ((j,k),(l,i)) then 1 else 0 := by
  simp only [flatD,cycle, Prod.mk.injEq]
  split_ifs <;> simp_all


def rotate (d : ℕ) : Side d ≃ Side d where
  toFun p := ((p.1.2,p.2.1),(p.2.2,p.1.1))
  invFun p := ((p.2.2,p.1.1),(p.1.2,p.2.1))
  left_inv := by intro; rfl
  right_inv := by intro; rfl

theorem diagonal_rank (F : Type) [RCLike F] (d : ℕ) :
    (flatD (cycle F d)).rank = d^4 := by
  have e : flatD (cycle F d) =
      (1 : Matrix (Side d) (Side d) F).submatrix (rotate d) (Equiv.refl _) := by
    ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,e⟩⟩
    rw [diagonal_entry, Matrix.submatrix_apply, Matrix.one_apply]
    change (if ((a,b),(c,e)) = ((j,k),(l,i)) then (1:F) else 0) =
      (if ((j,k),(l,i)) = ((a,b),(c,e)) then (1:F) else 0)
    split_ifs <;> simp_all [eq_comm]
  rw [e,Matrix.rank_submatrix, Matrix.rank_one]
  simp only [Side,Vertex,Fintype.card_prod,Fintype.card_fin]
  ring

def rearrange (d : ℕ) : Index d ≃ Index d where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv := by intro; rfl
  right_inv := by intro; rfl

theorem target_norm_sq (F : Type) [RCLike F] (d : ℕ) :
    ‖cycle F d‖^2 = (d:ℝ)^4 := by
  rw [EuclideanSpace.norm_sq_eq]
  have e : ∑ p : Index d, ‖cycle F d p‖^2 =
      ∑ p : Index d, (if p.2 = rotate d p.1 then (1:ℝ) else 0) := by
    apply Fintype.sum_equiv (rearrange d)
    rintro ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,⟨⟨k,l⟩,⟨c,e⟩⟩⟩
    change ‖flatD (cycle F d) ((i,j),(k,l)) ((a,b),(c,e))‖^2 =
      (if ((a,b),(c,e)) = ((j,k),(l,i)) then (1:ℝ) else 0)
    rw [diagonal_entry]
    split <;> simp
  rw [e,Fintype.sum_prod_type]
  simp [Side,Vertex]
  ring

theorem cycle_ne_zero (F : Type) [RCLike F] (hd : 0 < d) : cycle F d ≠ 0 := by
  intro h
  let i : Fin d := ⟨0,hd⟩
  have hh := diagonal_entry (F:=F) i i i i i i i i
  rw [h] at hh
  simp [flatD] at hh

/-- A finite two-cut correlation estimate, including the zero case.
This is the interface for the written ATG argument, not an axiom. -/
def twoCutBound (T : Tensor F d) (rB rD : ℕ) (q : ℝ) : Prop :=
  ∀ B D : Tensor F d, (flatB B).rank ≤ rB → (flatD D).rank ≤ rD →
    ‖⟪T,B+D⟫_F‖ ≤ q * ‖T‖ * ‖B+D‖

/-- Correlation controls distance, with no division by a possibly zero norm. -/
theorem corr_to_distance (T Y : Tensor F d) (q : ℝ)
    (hc : ‖⟪T,Y⟫_F‖ ≤ q * ‖T‖ * ‖Y‖) :
    √(1-q^2)*‖T‖ ≤ ‖T-Y‖ := by
  by_cases h : 0 ≤ 1-q^2
  · have h₁ := (RCLike.re_le_norm ⟪T,Y⟫_F).trans hc
    have h₂ : (√(1-q^2)*‖T‖)^2 ≤ ‖T-Y‖^2 := by
      rw [mul_pow, sq_sqrt h, norm_sub_sq (𝕜:=F)]
      nlinarith [sq_nonneg (‖Y‖-q*‖T‖)]
    nlinarith [norm_nonneg (T-Y)]
  · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge h),zero_mul]
    exact norm_nonneg _

/-- Certificate for ONE separating filter realization. The written argument
constructs one by independent signed permutations on edges 41 and 23.
The output errors refer to the residual and to A, never to B or D alone. -/
structure FilterCertificate (T A B D : Tensor F d) (rB rD : ℕ) (scale : ℝ) where
  M : Tensor F d →ₗ[F] Tensor F d
  fixes : M T = T
  budgetB : (flatB (M B)).rank ≤ rB
  budgetD : (flatD (M D)).rank ≤ rD
  good : ‖M (T-(A+B+D))‖ + ‖M A‖ ≤ ‖T-(A+B+D)‖ + scale*‖A‖

/-- Conditional finite cancellation bound on the actual tensor, A isolated.
External inputs are separately quantified. In particular no feasibility or
infeasibility of the original open point is assumed. -/
theorem cancellation (A B D : Tensor F d) (ε q scale : ℝ) (rB rD : ℕ)
    (success : ‖cycle F d-(A+B+D)‖ ≤ ε * ‖cycle F d‖)
    (price : twoCutBound (cycle F d) rB rD q)
    (cert : FilterCertificate (cycle F d) A B D rB rD scale) :
    (√(1-q^2)-ε) * ‖cycle F d‖ ≤ scale*‖A‖ := by
  let T := cycle F d
  have h := corr_to_distance T (cert.M B + cert.M D) q
    (price _ _ cert.budgetB cert.budgetD)
  have idn : T-(cert.M B+cert.M D) = cert.M (T-(A+B+D)) + cert.M A := by
    rw [map_sub,map_add,map_add,show cert.M T = T from cert.fixes]
    abel
  rw [idn] at h
  have h' := (h.trans (norm_add_le _ _)).trans cert.good
  unfold T at h'
  linarith

open Finset

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
lemma first_moment (f : Ω → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∑ w, (f w)^2 ≤ (Fintype.card Ω:ℝ) * a^2) :
    ∑ w, f w ≤ (Fintype.card Ω:ℝ) * a := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Ω => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at e
  have hp := Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω)
  have t := e.trans (mul_le_mul_of_nonneg_left h hp)
  have t' : (∑ w, f w)^2 ≤ ((Fintype.card Ω:ℝ)*a)^2 := by
    nlinarith only [t]
  nlinarith only [t',mul_nonneg hp ha]

/-- A finite ensemble lemma. The two filtered residuals need not be independent. -/
theorem extract_certificate (T A B D : Tensor F d) (rB rD : ℕ) (scale : ℝ)
    (hs : 0 ≤ scale) (M : Ω → Tensor F d →ₗ[F] Tensor F d)
    (hf : ∀ w, M w T = T)
    (hb : ∀ w, (flatB (M w B)).rank ≤ rB)
    (hd : ∀ w, (flatD (M w D)).rank ≤ rD)
    (he : ∑ w, ‖M w (T-(A+B+D))‖^2 ≤ (Fintype.card Ω:ℝ)*‖T-(A+B+D)‖^2)
    (ha : ∑ w, ‖M w A‖^2 ≤ (Fintype.card Ω:ℝ)*(scale*‖A‖)^2) :
    Nonempty (FilterCertificate T A B D rB rD scale) := by
  have r := first_moment (fun w => ‖M w (T-(A+B+D))‖) _ (norm_nonneg _) he
  have s := first_moment (fun w => ‖M w A‖) _ (mul_nonneg hs (norm_nonneg _)) ha
  have t : ∑ w, (‖M w (T-(A+B+D))‖ + ‖M w A‖) ≤
      ∑ _ : Ω, (‖T-(A+B+D)‖ + scale*‖A‖) := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add]
    exact add_le_add r s
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_sum_le univ_nonempty t
  exact ⟨⟨M w,hf w,hb w,hd w,hw⟩⟩

noncomputable def variance (m : ℕ) : ℝ := (3*(m:ℝ)+1)/2^m

/-- A randomized map interface. The rank bounds and second moments have
written proofs. They are hypotheses here, with actual flattening ranks. -/
structure AveragingFamily (F : Type) [RCLike F] (d m : ℕ) (Ω : Type)
    [Fintype Ω] where
  M : Ω → Tensor F d →ₗ[F] Tensor F d
  fixes : ∀ w, M w (cycle F d) = cycle F d
  rankB : ∀ w X, (flatB (M w X)).rank ≤ (m+1)*(flatB X).rank
  rankD : ∀ w X, (flatD (M w X)).rank ≤ (2*m+1)*2^m*(flatD X).rank
  moment : ∀ X, ∑ w, ‖M w X‖^2 ≤ (Fintype.card Ω:ℝ)*‖X‖^2
  attenuate : ∀ X, ∑ w, ‖M w X‖^2 ≤ (Fintype.card Ω:ℝ)*
    ((((flatA X).rank:ℝ)/(d:ℝ)^2 + variance m)*‖X‖^2)

/-- Conditional inequality in the original space, isolating A. The sign-
permutation filter and the two-cut ATG input remain visible hypotheses. -/
theorem finite_bound (A B D : Tensor F d) (ε q : ℝ) (m : ℕ)
    (s : AveragingFamily F d m Ω)
    (price : twoCutBound (cycle F d) ((m+1)*(flatB B).rank)
        ((2*m+1)*2^m*(flatD D).rank) q)
    (success : ‖cycle F d-(A+B+D)‖ ≤ ε*‖cycle F d‖) :
    (√(1-q^2)-ε) * ‖cycle F d‖ ≤
      √(((flatA A).rank:ℝ)/(d:ℝ)^2 + variance m)*‖A‖ := by
  have pos : 0 ≤ ((flatA A).rank:ℝ)/(d:ℝ)^2 + variance m := by
    unfold variance; positivity
  have h := s.attenuate A
  have h' : ∑ w, ‖s.M w A‖^2 ≤ (Fintype.card Ω:ℝ)*
      (√(((flatA A).rank:ℝ)/(d:ℝ)^2 + variance m)*‖A‖)^2 := by
    rw [mul_pow, sq_sqrt pos]
    exact h
  obtain ⟨cert⟩ := extract_certificate _ A B D _ _ _ (sqrt_nonneg _) s.M s.fixes
      (fun w => s.rankB w B) (fun w => s.rankD w D) (s.moment _) h'
  exact cancellation A B D ε q _ _ _ success price cert

end FourCycle
#print axioms FourCycle.diagonal_entry
#print axioms FourCycle.cycle_ne_zero
#print axioms FourCycle.cancellation
#print axioms FourCycle.finite_bound
#print axioms FourCycle.diagonal_rank
#print axioms FourCycle.target_norm_sq

namespace FourCycle
open Finset

/-- W has entries +1/2^m on block indices i+j=m and -2/2^m
on i+j=m-1. These disjoint blocks have sizes 2^i by 2^j. -/
def weight (m i j : ℕ) : ℤ :=
  if i+j=m then 1 else if i+j+1=m then -2 else 0

theorem weight_symm (m i j : ℕ) : weight m i j = weight m j i := by
  unfold weight; rw [Nat.add_comm]

/-- Sum over a row before dividing by 2^m. -/
theorem row_mass (m i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range (m+1), (2:ℤ)^j * weight m i j = if i=m then 1 else 0 := by
  by_cases h : i=m
  · subst i
    have e : ∀ j, (2:ℤ)^j * weight m m j = if j=0 then 1 else 0 := by
      intro j
      by_cases hj : j=0
      · subst j; simp [weight]
      · simp [weight, hj,show m+j+1≠m by omega]
    simp [e]
  · have e : ∀ j, (2:ℤ)^j * weight m i j =
        (if j=m-i then (2:ℤ)^(m-i) else 0) -
        (if j=m-i-1 then (2:ℤ)^(m-i-1)*2 else 0) := by
      intro j; unfold weight
      split_ifs <;> first | omega | (subst j; ring)
    simp only [e,sum_sub_distrib,sum_ite_eq',mem_range,if_pos (show m-i<m+1 by omega),
      if_pos (show m-i-1<m+1 by omega),if_neg h]
    rw [← pow_succ,show m-i-1+1=m-i by omega,sub_self]

/-- Mass contributed by the squares in an integer row. -/
theorem square_row (m i : ℕ) (hi : i ≤ m) :
    (2:ℤ)^i * (∑ j ∈ range (m+1), (2:ℤ)^j * (weight m i j)^2) =
      (2:ℤ)^m * (if i=m then 1 else 3) := by
  rw [mul_sum]
  have e : ∀ j, (2:ℤ)^i * (2^j * (weight m i j)^2) =
      (if j=m-i then (2:ℤ)^m else 0) +
      (if i+j+1=m then (2:ℤ)^m*2 else 0) := by
    intro j; rw [← mul_assoc,← pow_add]
    by_cases hx : i+j=m
    · rw [weight,if_pos hx,if_pos (show j=m-i by omega),if_neg (show i+j+1≠m by omega),hx]; ring
    by_cases hy : i+j+1=m
    · simp only [weight,if_neg hx,if_pos hy,if_neg (show j≠m-i by omega),zero_add]
      rw [← hy,pow_succ];ring
    simp [weight,hx,hy,show j≠m-i by omega]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_range,if_pos (show m-i<m+1 by omega)]
  by_cases h : i=m
  · simp [h,show ∀ j : ℕ, m+j+1≠m by intro j;omega]
  have r : ∀ j : ℕ, i+j+1=m ↔ j=m-i-1 := by intro j; omega
  simp only [r,sum_ite_eq',mem_range,if_pos (show m-i-1<m+1 by omega),if_neg h]
  ring

theorem total_squares (m : ℕ) :
    ∑ i ∈ range (m+1), (2:ℤ)^i *
      (∑ j ∈ range (m+1), (2:ℤ)^j * (weight m i j)^2) =
      (2:ℤ)^m * (3*m+1) := by
  rw [sum_range_succ,square_row m m le_rfl,if_pos rfl]
  have key : ∑ i ∈ range m, (2:ℤ)^i *
      (∑ j ∈ range (m+1), (2:ℤ)^j * (weight m i j)^2) =
      ∑ _i ∈ range m, (2:ℤ)^m*3 := by
    apply sum_congr rfl
    intro i hi
    rw [square_row m i (mem_range.mp hi).le,if_neg (mem_range.mp hi).ne]
  rw [key,sum_const,card_range,nsmul_eq_mul]
  ring

/-- A limitation of any estimate charging one D copy per nonzero weight. -/
theorem support_limit {ι : Type} (support : Finset ι) (w : ι → ℝ)
    (h : ∑ i ∈ support, w i = 1) :
    1 ≤ (support.card:ℝ) * ∑ i ∈ support, (w i)^2 := by
  have t := sum_mul_sq_le_sq_mul_sq support (fun _ => (1:ℝ)) w
  simpa only [one_mul,h,one_pow,sum_const,nsmul_eq_mul,mul_one] using t

end FourCycle
#print axioms FourCycle.row_mass
#print axioms FourCycle.total_squares
#print axioms FourCycle.support_limit

namespace FourCycle

/-- Arithmetic for the explicit common direction at d = 2^100000.
The last clause uses 22/7 in place of pi. -/
theorem price_arithmetic :
    (1:ℝ)+14/100000+198/10000 < 102/100 ∧
    ((18:ℝ)/5+(10000+15)/100000+198/10000-2)^2 < 4-(102/100)^2 ∧
    3*4*((22:ℝ)/7) < 100000*(198/10000:ℝ)^2 ∧
    ((1:ℝ)/2+36/100)^2 < 3/4 ∧
    (30002:ℝ) < (36/100)^2*2^18 := by
  norm_num

/-- Real-variable part of the squared-error estimate for four orthogonal
sectors. p is the squared norm of the fully projected sector. -/
theorem sector_bound {p u v w n z r b : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hb0 : 0 ≤ b) (hs : p+u+v+w=n) (hP : p ≤ r*n) (hle : z ≤ b) (hb : b ≤ 1) :
    p+z*(u+v)+b*w ≤ n ∧ p+z*(u+v)+b*w ≤ (r+b)*n := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (hle.trans hb) (add_nonneg hu hv),
      mul_le_mul_of_nonneg_right hb hw]
  · nlinarith [mul_le_mul_of_nonneg_right hle (add_nonneg hu hv),
        mul_nonneg hb0 hp, congrArg (fun x : ℝ => b*x) hs]

end FourCycle
#print axioms FourCycle.price_arithmetic
#print axioms FourCycle.sector_bound

/- ===== Empirical.lean ===== -/

/-! A deterministic choice of a short empirical average.
There is no independence hypothesis on the final selected operators. -/
noncomputable section
namespace FourCycle
open Finset Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}
abbrev Op (F : Type) [RCLike F] (d : ℕ) := Tensor F d →ₗ[ℝ] Tensor F d
abbrev Mat (F : Type) (d : ℕ) := Matrix (Side d) (Side d) F

lemma radd {ι : Type} [Fintype ι] (A B : Matrix ι ι F) :
    (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h : LinearMap.range (A.mulVecLin+B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans
    ((Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

lemma rscale {ι : Type} [Fintype ι] (a : ℝ) (A : Matrix ι ι F) :
    (a • A).rank ≤ A.rank := by
  classical
  have e : a • A = Matrix.diagonal (fun _ => (a : F)) * A := by
    ext i j
    simp [Matrix.diagonal_mul,RCLike.real_smul_eq_coe_mul]
  rw [e]; exact Matrix.rank_mul_le_right _ _

def cost (u : Op F d) (n : ℕ) :=
  ∀ X, (flatD (u X)).rank ≤ n * (flatD X).rank
def left (u : Op F d) :=
  ∀ X, ∃ L : Mat F d, flatB (u X) = L * flatB X
def right (u : Op F d) :=
  ∀ X, ∃ R : Mat F d, flatB (u X) = flatB X * R

lemma cost_add {u v : Op F d} {i j} (hu : cost u i) (hv : cost v j) :
    cost (u+v) (i+j) := by
  intro X
  rw [add_mul]
  exact (radd (flatD (u X)) (flatD (v X))).trans (Nat.add_le_add (hu X) (hv X))

lemma cost_scale {u : Op F d} {i} (hu : cost u i) (a : ℝ) :
    cost (a • u) i := by
  intro X
  exact (rscale a (flatD (u X))).trans (hu X)

structure Closed (good : Op F d → Prop) : Prop where
  zero : good 0
  add : ∀ {u v}, good u → good v → good (u+v)
  scale : ∀ a : ℝ, ∀ {u}, good u → good (a • u)

lemma leftClosed : Closed (left (F:=F) (d:=d)) where
  zero X := ⟨0, (Matrix.zero_mul _).symm⟩
  add h k X := by
    obtain ⟨L,hL⟩ := h X
    obtain ⟨R,hR⟩ := k X
    exact ⟨L+R, by rw [Matrix.add_mul,← hL,← hR];rfl⟩
  scale a {u} h X := by
    obtain ⟨L,hL⟩ := h X
    exact ⟨a • L, by rw [Matrix.smul_mul,← hL];rfl⟩

lemma rightClosed : Closed (right (F:=F) (d:=d)) where
  zero X := ⟨0, (Matrix.mul_zero _).symm⟩
  add h k X := by
    obtain ⟨L,hL⟩ := h X
    obtain ⟨R,hR⟩ := k X
    exact ⟨L+R, by rw [Matrix.mul_add,← hL,← hR];rfl⟩
  scale a {u} h X := by
    obtain ⟨L,hL⟩ := h X
    exact ⟨a • L, by rw [Matrix.mul_smul,← hL];rfl⟩

variable {I : Type} [Fintype I] [hI : Nonempty I]
include hI
def mean (g : I → Op F d) : Op F d := (Fintype.card I : ℝ)⁻¹ • ∑ i, g i

lemma mean_sum (g : I → Op F d) (X : Tensor F d) :
    ∑ i, g i X = (Fintype.card I : ℝ) • mean g X := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [mean,LinearMap.sum_apply,smul_smul,h]

lemma mean_contract (g : I → Op F d) (iso : ∀ i X, ‖g i X‖ = ‖X‖)
    (X : Tensor F d) : ‖mean g X‖ ≤ ‖X‖ := by
  have h := norm_sum_le (univ : Finset I) (fun i => g i X)
  rw [mean_sum, norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card I)] at h
  simp only [iso,sum_const,card_univ,nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast Fintype.card_pos)

lemma pick (g : I → Op F d) (X Y : Tensor F d) :
    ∃ i, ⟪Y, g i X - mean g X⟫_ℝ ≤ 0 := by
  have h : (∑ i, ⟪Y, g i X - mean g X⟫_ℝ) ≤ ∑ _ : I, (0:ℝ) := by
    rw [← inner_sum, sum_sub_distrib, mean_sum, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, sub_self, inner_zero_right,sum_const_zero]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i,hi⟩

theorem empirical (g : I → Op F d) (good : Op F d → Prop) (cl : Closed good)
    (nice : ∀ i, good (g i)) (fix : ∀ i, g i (cycle F d) = cycle F d)
    (iso : ∀ i X, ‖g i X‖ = ‖X‖) (rank : ∀ i, cost (g i) 1)
    (X : Tensor F d) (k : ℕ) :
    ∃ u : Op F d, good u ∧ u (cycle F d) = cycle F d ∧ cost u (4^k) ∧
      ‖u X - mean g X‖ ≤ (2/(2:ℝ)^k)*‖X‖ := by
  have aux : ∀ n : ℕ, ∃ v : Op F d, good v ∧ v (cycle F d) = (n:ℝ) • cycle F d ∧
      cost v n ∧ ‖v X - (n:ℝ) • mean g X‖^2 ≤ n * (2*‖X‖)^2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨0,cl.zero,by simp,?_,by simp⟩
      intro Z
      change (0 : Mat F d).rank ≤ _
      simp
    | succ n ih =>
      obtain ⟨v,hv,hf,hr,he⟩ := ih
      obtain ⟨i,hi⟩ := pick g X (v X - (n:ℝ) • mean g X)
      refine ⟨v+g i, cl.add hv (nice i), ?_, cost_add hr (rank i), ?_⟩
      · rw [LinearMap.add_apply,hf,fix,Nat.cast_succ,add_smul,one_smul]
      · have hle : ‖g i X - mean g X‖ ≤ 2*‖X‖ := by
          apply (norm_sub_le _ _).trans
          rw [iso,two_mul]
          exact add_le_add le_rfl (mean_contract g iso X)
        rw [LinearMap.add_apply,Nat.cast_succ,add_smul,one_smul,add_sub_add_comm,norm_add_sq_real]
        nlinarith only [he,hi,pow_le_pow_left₀ (norm_nonneg _) hle 2]
  obtain ⟨v,hv,hf,hr,he⟩ := aux (4^k)
  let N : ℝ := ↑((4:ℕ)^k)
  have hn : 0 < N := by unfold N; positivity
  refine ⟨N⁻¹ • v, cl.scale _ hv, ?_,cost_scale hr _, ?_⟩
  · rw [LinearMap.smul_apply,hf,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
  · have hpow : N = ((2:ℝ)^k)^2 := by
      unfold N; rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm, pow_mul];norm_num
    have h : ‖v X - N • mean g X‖ ≤ 2^k * (2*‖X‖) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,← hpow]
      exact he
    rw [LinearMap.smul_apply,show N⁻¹ • v X - mean g X =
        N⁻¹ • (v X - N • mean g X) by rw [smul_sub,smul_smul,inv_mul_cancel₀ hn.ne',one_smul],
        norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ N⁻¹)]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ N⁻¹)).trans
    rw [hpow]
    apply le_of_eq;field_simp

end FourCycle
end

/- ===== Sparse.lean ===== -/
noncomputable section
namespace FourCycle
open Real
variable {F : Type} [RCLike F] {d : ℕ}

def Samples (P : Op F d) (side : Op F d → Prop) :=
  ∀ (X : Tensor F d) (k : ℕ), ∃ u : Op F d, side u ∧ u (cycle F d) = cycle F d ∧
  cost u (4^k) ∧ ‖u X - P X‖ ≤ (2/2^k)*‖X‖

def bcost (u : Op F d) (n : ℕ) := ∀ X, (flatB (u X)).rank ≤ n * (flatB X).rank
lemma b_comp {u v : Op F d} (l : left u) (r : right v) : bcost (u.comp v) 1 := by
  intro X
  obtain ⟨L,p⟩ := l (v X)
  obtain ⟨R,q⟩ := r X
  rw [LinearMap.comp_apply,p,q,one_mul]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
lemma d_comp {u v : Op F d} {i j} (l : cost u i) (r : cost v j) :
    cost (u.comp v) (i*j) := by
  intro X
  rw [mul_assoc]
  exact (l _).trans (Nat.mul_le_mul_left _ (r _))
lemma b_add {u v : Op F d} {i j} (hu : bcost u i) (hv : bcost v j) :
    bcost (u+v) (i+j) := by
  intro X
  rw [add_mul]
  exact (radd (flatB (u X)) (flatB (v X))).trans (Nat.add_le_add (hu X) (hv X))

/-- Telescoping sparse average. At level i, use H_i - H_(i-1) on the column
side and approximate P on that difference with only 4^j row samples. -/
theorem sparse_aux (P Q : Op F d) (p : Samples P left) (q : Samples Q right)
    (contractQ : ∀ X, ‖Q X‖ ≤ ‖X‖) (X : Tensor F d) (i j : ℕ) :
    ∃ H R : Op F d, right H ∧ H (cycle F d) = cycle F d ∧ cost H (4^i) ∧
      ‖H X - Q X‖ ≤ (2/2^i)*‖X‖ ∧
      R (cycle F d) = cycle F d ∧ bcost R (i+1) ∧ cost R ((2*i+1)*4^(i+j)) ∧
      ‖R X - P (H X)‖ ≤ ((12*(i:ℝ)+6)/2^(i+j))*‖X‖ := by
  induction i generalizing j with
  | zero =>
    obtain ⟨J,hr,ht,hj,hw⟩ := q X 0
    obtain ⟨K,hk,hs,hd,hu⟩ := p (J X) j
    have hJ : ‖J X‖ ≤ 3*‖X‖ := by
      have Hq : ‖Q X‖ ≤ ‖X‖ := by exact contractQ X
      have w := norm_sub_norm_le (J X) (Q X)
      norm_num at hw
      linarith
    refine ⟨J,K.comp J,hr,ht,hj,hw,?_,b_comp hk hr,?_,?_⟩
    · rw [LinearMap.comp_apply,ht,hs]
    · simpa using d_comp hd hj
    · rw [LinearMap.comp_apply]
      apply hu.trans
      apply (mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 2/2^j)).trans
      norm_num
      apply le_of_eq; ring
  | succ i ih =>
    obtain ⟨H,R,hh,hf,hc,he,rf,rb,rd,re⟩ := ih (j+1)
    obtain ⟨J,hj,jf,jc,je⟩ := q X (i+1)
    let V := J-H
    have vr : right V := by
      simpa [V,sub_eq_add_neg] using rightClosed.add hj (rightClosed.scale (-1) hh)
    have vc : cost V (4^(i+1)+4^i) := by
      simpa [V,sub_eq_add_neg] using cost_add jc (cost_scale hc (-1))
    obtain ⟨K,hk,kf,kc,ke⟩ := p (V X) j
    refine ⟨J,R+K.comp V,hj,jf,jc,je,?_,b_add rb (b_comp hk vr),?_,?_⟩
    · simp [V,rf,jf,hf]
    · have hh' := cost_add rd (d_comp kc vc)
      intro Z
      apply (hh' Z).trans
      apply Nat.mul_le_mul_right
      rw [show i+(j+1)=i+1+j by omega, pow_add 4 (i+1) j]
      have hz : 4^i ≤ (4:ℕ)^(i+1) := by rw [pow_succ]; omega
      nlinarith only [Nat.mul_le_mul_left (4^j) hz]
    · have hv : ‖V X‖ ≤ (6 / 2^(i+1))*‖X‖ := by
        have ht := norm_sub_le (J X - Q X) (H X - Q X)
        rw [sub_sub_sub_cancel_right] at ht
        apply (ht.trans (add_le_add je he)).trans
        rw [pow_succ]
        apply le_of_eq;field_simp;ring
      have step := ke.trans (mul_le_mul_of_nonneg_left hv (by positivity))
      rw [LinearMap.add_apply,LinearMap.comp_apply,show R X+K (V X)-P (J X) =
         (R X-P (H X))+(K (V X)-P (V X)) by simp only [V,LinearMap.sub_apply,map_sub];abel]
      apply ((norm_add_le _ _).trans (add_le_add re step)).trans
      rw [show i+(j+1)=i+1+j by omega, pow_add _ (i+1) j,Nat.cast_succ]
      apply le_of_eq;field_simp;ring

theorem sparse (P Q : Op F d) (p : Samples P left) (q : Samples Q right)
    (contractP : ∀ X, ‖P X‖ ≤ ‖X‖) (contractQ : ∀ X, ‖Q X‖ ≤ ‖X‖)
    (X : Tensor F d) (k : ℕ) :
    ∃ R : Op F d, R (cycle F d) = cycle F d ∧ bcost R (k+1) ∧ cost R ((2*k+1)*4^k) ∧
      ‖R X - P (Q X)‖ ≤ ((12*(k:ℝ)+8)/2^k)*‖X‖ := by
  obtain ⟨H,R,_,_,_,he,rf,rb,rd,re⟩ := sparse_aux P Q p q contractQ X k 0
  refine ⟨R,rf,rb,rd,?_⟩
  have h := norm_add_le (R X-P (H X)) (P (H X)-P (Q X))
  rw [sub_add_sub_cancel] at h
  have h' := (contractP _).trans he
  rw [map_sub] at h'
  apply (h.trans (add_le_add re h')).trans
  simp only [Nat.add_zero]
  apply le_of_eq;ring
end FourCycle
end

/- ===== Trace.lean ===== -/
noncomputable section
namespace FourCycle
open Finset Real
open scoped InnerProductSpace
variable {F I J : Type} [RCLike F] [Fintype I] [Fintype J]

lemma sub_rank (A : Matrix I I F) (f g : J → I) :
    (A.submatrix f g).rank ≤ A.rank := by
  have h := Matrix.rank_submatrix_le f (Equiv.refl I) A
  have k := Matrix.rank_submatrix_le g (Equiv.refl J)
    (A.submatrix f (Equiv.refl I)).transpose
  rw [Matrix.rank_transpose] at k
  rw [← Matrix.rank_transpose]
  exact k.trans h

lemma lp_sum {K : Type} [Fintype K] (z : K → EuclideanSpace F I) (i : I) :
    (∑ k, z k) i = ∑ k, z k i :=
  map_sum (PiLp.proj (𝕜:=F) 2 (fun _ : I => F) i) z univ

/-- Cauchy-Schwarz on each coordinate of the column space, then on the diagonal. -/
lemma trace_bound (M : Matrix I I F) :
    ‖∑ i, M i i‖^2 ≤ (M.rank:ℝ) * ∑ i, ∑ j, ‖M j i‖^2 := by
  let e := (WithLp.linearEquiv 2 F (I → F)).symm
  let W := Submodule.span F (Set.range M.col)
  let V := W.map e.toLinearMap
  let x : I → V := fun i => ⟨e (M.col i), Submodule.mem_map.mpr
    ⟨M.col i,Submodule.subset_span (Set.mem_range_self i),rfl⟩⟩
  let b := stdOrthonormalBasis F V
  let a (i : I) := ∑ k, ‖(b k).val i‖^2
  have pos (i : I) : 0 ≤ a i := sum_nonneg fun _ _ => sq_nonneg _
  have ha : ∑ i, a i = M.rank := by
    unfold a
    rw [sum_comm]
    have hs (k) : ∑ i, ‖(b k).val i‖^2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq]
      change ‖b k‖^2 = _
      rw [b.orthonormal.1 k,one_pow]
    simp only [hs, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [Matrix.rank_eq_finrank_span_cols,e.finrank_map_eq]
  have hx (i) : ‖x i‖^2 = ∑ j, ‖M j i‖^2 :=
    EuclideanSpace.norm_sq_eq (e (M.col i))
  have hi (i : I) : ‖M i i‖ ≤ √(a i) * ‖x i‖ := by
    have he : M i i = ∑ k, b.repr (x i) k * (b k).val i := by
      have heq := congrArg (fun y : V => y.val i) (b.sum_repr (x i))
      dsimp only at heq
      rw [Submodule.coe_sum,lp_sum] at heq
      exact heq.symm
    rw [he]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul]
    apply le_of_sq_le_sq _ (by positivity)
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun k => ‖b.repr (x i) k‖)
      (fun k => ‖(b k).val i‖)
    rw [← EuclideanSpace.norm_sq_eq,LinearIsometryEquiv.norm_map] at hh
    rw [mul_pow,sq_sqrt (pos i),mul_comm]
    exact hh
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => √(a i)) (fun i => ‖x i‖)
  simp only [sq_sqrt (pos _),ha,hx] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => hi i)) 2).trans hh
end FourCycle
end

/- ===== Actions.lean ===== -/
noncomputable section
namespace FourCycle
open Finset Real
variable {F : Type} [RCLike F] {d : ℕ}

abbrev Sample (d : ℕ) := Fin d × (Fin d → Bool)
def signAt (F : Type) [RCLike F] (s : Fin d → Bool) (i : Fin d) : F :=
  if s i then 1 else -1
@[simp] lemma sign_sq (s : Fin d → Bool) (i : Fin d) :
    signAt F s i * signAt F s i = 1 := by unfold signAt;split <;> simp
@[simp] lemma norm_sign (s : Fin d → Bool) (i : Fin d) :
    ‖signAt F s i‖ = 1 := by unfold signAt;split <;> simp

def twist (e : Equiv.Perm (Index d)) (a : Index d → F) : Op F d where
  toFun X := WithLp.toLp 2 (fun x => a x * X (e x))
  map_add' X Y := by ext i; simp [mul_add]
  map_smul' r X := by ext i; simp [RCLike.real_smul_eq_coe_mul,mul_left_comm]

lemma twist_iso (e : Equiv.Perm (Index d)) (a : Index d → F) (h : ∀ i, ‖a i‖ = 1)
    (X : Tensor F d) : ‖twist e a X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Fintype.sum_equiv e
  intro x
  change ‖a x * X (e x)‖^2 = _
  rw [norm_mul,h,one_mul]

variable [NeZero d]

def shift1 (t : Fin d) : Equiv.Perm (Vertex d) :=
  (Equiv.addRight t).prodCongr (Equiv.refl _)
def shift2 (t : Fin d) : Equiv.Perm (Vertex d) :=
  (Equiv.refl _).prodCongr (Equiv.addRight t)
def edgeG (t : Fin d) : Equiv.Perm (Index d) :=
  ((shift1 t).prodCongr (Equiv.refl _)).prodCongr
    ((Equiv.refl _).prodCongr (shift2 t))
def edgeH (t : Fin d) : Equiv.Perm (Index d) :=
  ((Equiv.refl _).prodCongr (shift2 t)).prodCongr
    ((shift1 t).prodCongr (Equiv.refl _))
def G (u : Sample d) : Op F d := twist (edgeG u.1)
  (fun p => signAt F u.2 p.1.1.1 * signAt F u.2 p.2.2.2)
def H (u : Sample d) : Op F d := twist (edgeH u.1)
  (fun p => signAt F u.2 p.1.2.2 * signAt F u.2 p.2.1.1)

lemma Gfix (u : Sample d) : G u (cycle F d) = cycle F d := by
  ext ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,⟨⟨c,e⟩,⟨l,r⟩⟩⟩
  change signAt F u.2 i * signAt F u.2 r *
    (if j=a ∧ b=c ∧ e=l ∧ r+u.1=i+u.1 then 1 else 0) =
    (if j=a ∧ b=c ∧ e=l ∧ r=i then 1 else 0)
  simp only [add_left_inj]; split
  · rename_i he; rw [he.2.2.2,sign_sq,one_mul]
  · rw [mul_zero]

lemma Hfix (u : Sample d) : H u (cycle F d) = cycle F d := by
  ext ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,⟨⟨c,e⟩,⟨l,r⟩⟩⟩
  change signAt F u.2 b * signAt F u.2 c *
    (if j=a ∧ b+u.1=c+u.1 ∧ e=l ∧ r=i then 1 else 0) =
    (if j=a ∧ b=c ∧ e=l ∧ r=i then 1 else 0)
  simp only [add_left_inj]; split
  · rename_i he; rw [he.2.1,sign_sq,one_mul]
  · rw [mul_zero]

lemma Giso (u : Sample d) (X : Tensor F d) : ‖G u X‖ = ‖X‖ :=
  twist_iso _ _ (by intro i;simp [norm_mul]) X
lemma Hiso (u : Sample d) (X : Tensor F d) : ‖H u X‖ = ‖X‖ :=
  twist_iso _ _ (by intro i;simp [norm_mul]) X

lemma Gleft (u : Sample d) : left (G (F:=F) u) := by
  intro X
  let L : Mat F d := fun i j => if (shift1 u.1 i.1,shift2 u.1 i.2)=j
    then signAt F u.2 i.1.1 * signAt F u.2 i.2.2 else 0
  refine ⟨L,?_⟩
  ext i j
  rw [Matrix.mul_apply];simp only [L,ite_mul,zero_mul,Fintype.sum_ite_eq]
  rfl
lemma Hright (u : Sample d) : right (H (F:=F) u) := by
  intro X
  let R : Mat F d := fun i j => if (shift2 u.1 j.1,shift1 u.1 j.2)=i
    then signAt F u.2 j.1.2 * signAt F u.2 j.2.1 else 0
  refine ⟨R,?_⟩
  ext i j
  rw [Matrix.mul_apply];simp only [R,mul_ite,mul_zero,Fintype.sum_ite_eq]
  rw [mul_comm];rfl

omit [NeZero d] in
lemma dRank (U V : Mat F d) (f g : Equiv.Perm (Side d)) (a b : Side d → F)
    (h : ∀ i j, V i j = (a i * b j) * U (f i) (g j)) : V.rank ≤ U.rank := by
  have e : V = (Matrix.diagonal a * U.submatrix f g) * Matrix.diagonal b := by
    ext i j;rw [h,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix_apply];ring
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix U f g).le)

lemma Gcost (u : Sample d) : cost (G (F:=F) u) 1 := by
  intro X;rw [one_mul]
  exact dRank _ _ ((shift1 u.1).prodCongr (Equiv.refl _))
    ((Equiv.refl _).prodCongr (shift2 u.1))
    (fun i => signAt F u.2 i.1.1) (fun j => signAt F u.2 j.2.2) (fun _ _ => rfl)
lemma Hcost (u : Sample d) : cost (H (F:=F) u) 1 := by
  intro X;rw [one_mul]
  apply dRank _ _ ((Equiv.refl _).prodCongr (shift1 u.1))
    ((shift2 u.1).prodCongr (Equiv.refl _))
    (fun i => signAt F u.2 i.2.1) (fun j => signAt F u.2 j.1.2)
  intro i j;rw [mul_comm (signAt F u.2 i.2.1)];rfl

def P (F : Type) [RCLike F] (d : ℕ) [NeZero d] : Op F d := mean G
def Q (F : Type) [RCLike F] (d : ℕ) [NeZero d] : Op F d := mean H

theorem available (X : Tensor F d) (k : ℕ) :
    ∃ R : Op F d, R (cycle F d) = cycle F d ∧ bcost R (k+1) ∧ cost R ((2*k+1)*4^k) ∧
      ‖R X - P F d (Q F d X)‖ ≤ ((12*(k:ℝ)+8)/2^k)*‖X‖ :=
  sparse _ _ (empirical G left leftClosed Gleft Gfix Giso Gcost)
    (empirical H right rightClosed Hright Hfix Hiso Hcost)
    (mean_contract _ Giso) (mean_contract _ Hiso) X k
end FourCycle
end

/- ===== Projection.lean ===== -/
noncomputable section
namespace FourCycle
open Finset Real
variable {F : Type} [RCLike F] {d : ℕ}

lemma cancel_sign (i j : Fin d) (h : i ≠ j) (z : F) :
    ∑ s : Fin d → Bool, signAt F s i * signAt F s j * z = 0 := by
  let flip (s : Fin d → Bool) := fun k => if k=i then !(s k) else s k
  let e : Equiv.Perm (Fin d → Bool) :=
    ⟨flip,flip,by intro s;funext k;by_cases p : k=i <;> simp [flip,p],
     by intro s;funext k;by_cases p : k=i <;> simp [flip,p]⟩
  let f (s : Fin d → Bool) := signAt F s i * signAt F s j * z
  have neg (s) : f (e s) = -f s := by
    change f (flip s) = _
    have p : signAt F (flip s) i = -signAt F s i := by
      cases hs : s i <;> simp [signAt,flip,hs]
    have q : signAt F (flip s) j = signAt F s j := by simp [signAt,flip,h.symm]
    simp only [f,p,q,neg_mul]
  have eq := Equiv.sum_comp e f
  simp only [neg,sum_neg_distrib] at eq
  have z0 : (2:F) * (∑ s, f s) = 0 := by rw [two_mul,← sub_neg_eq_add,eq,sub_self]
  exact (mul_eq_zero.mp z0).resolve_left two_ne_zero

lemma mean_entry (g : Sample d → Op F d) (X : Tensor F d) (p : Index d)
    (i j : Fin d) (f : Fin d → F)
    (h : ∀ u, g u X p = signAt F u.2 i * signAt F u.2 j * f u.1) :
    mean g X p = if i=j then (d:ℝ)⁻¹ • (∑ t, f t) else 0 := by
  rw [mean,LinearMap.smul_apply,PiLp.smul_apply,LinearMap.sum_apply,lp_sum,
      Fintype.sum_prod_type]
  simp only [h]
  split
  · rename_i e; subst j
    let n := Fintype.card (Fin d → Bool)
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=Fin d → Bool)).ne'
    simp only [sign_sq,one_mul,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      ← smul_sum,smul_smul,Sample,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [mul_inv,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  · rename_i hn
    simp only [cancel_sign i j hn, sum_const_zero,smul_zero]

variable [NeZero d]
lemma P_entry (X : Tensor F d) (i j a b c e l r : Fin d) :
    P F d X (((i,j),(a,b)),((c,e),(l,r))) =
    if i=r then (d:ℝ)⁻¹ • ∑ t : Fin d, X (((t,j),(a,b)),((c,e),(l,t))) else 0 := by
  unfold P
  rw [mean_entry G X _ i r
    (fun t => X (((i+t,j),(a,b)),((c,e),(l,r+t)))) (fun _ => rfl)]
  by_cases h : i=r
  · subst r;rw [if_pos rfl,if_pos rfl];congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) (fun t => X (((t,j),(a,b)),((c,e),(l,t))))
  · rw [if_neg h,if_neg h]

lemma Q_entry (X : Tensor F d) (i j a b c e l r : Fin d) :
    Q F d X (((i,j),(a,b)),((c,e),(l,r))) =
    if b=c then (d:ℝ)⁻¹ • ∑ t : Fin d, X (((i,j),(a,t)),((t,e),(l,r))) else 0 := by
  unfold Q
  rw [mean_entry H X _ b c
    (fun t => X (((i,j),(a,b+t)),((c+t,e),(l,r)))) (fun _ => rfl)]
  by_cases h : b=c
  · subst c;rw [if_pos rfl,if_pos rfl];congr 1
    exact Equiv.sum_comp (Equiv.addLeft b) (fun t => X (((i,j),(a,t)),((t,e),(l,r))))
  · rw [if_neg h,if_neg h]

def layout (d : ℕ) : Side d × Side d ≃ Index d where
  toFun p := (((p.2.2.1,p.1.1.1),(p.1.1.2,p.2.2.2)),
    ((p.2.1.2,p.1.2.1),(p.1.2.2,p.2.1.1)))
  invFun p := (((p.1.1.2,p.1.2.1),(p.2.1.2,p.2.2.1)),
    ((p.2.2.2,p.2.1.1),(p.1.1.1,p.1.2.2)))
  left_inv := by intro; rfl
  right_inv := by intro; rfl

def block (X : Tensor F d) (w : Side d) : Matrix (Vertex d) (Vertex d) F :=
  (flatA X).submatrix (fun u => ((u.1,w.1.1),(w.1.2,u.2)))
    (fun v => ((v.2,w.2.1),(w.2.2,v.1)))

lemma PQ_entry (X : Tensor F d) (w : Side d) (v u : Vertex d) :
    P F d (Q F d X) (layout d (w,v,u)) =
    if u=v then ((d:ℝ)⁻¹*(d:ℝ)⁻¹) • (∑ i, block X w i i) else 0 := by
  rcases w with ⟨⟨j,a⟩,⟨e,l⟩⟩
  rcases v with ⟨r,c⟩
  rcases u with ⟨i,b⟩
  change P F d (Q F d X) (((i,j),(a,b)),((c,e),(l,r))) = _
  rw [P_entry]
  simp only [Q_entry,Prod.mk.injEq]
  by_cases h : i=r
  · by_cases k : b=c
    · subst r;subst c
      simp only [if_true,and_self,← smul_sum,smul_smul]
      rw [Fintype.sum_prod_type]
      rfl
    · simp [h,k]
  · simp [h]

lemma block_energy (X : Tensor F d) (w : Side d) :
    ∑ v, ∑ u, ‖P F d (Q F d X) (layout d (w,v,u))‖^2 ≤
    ((flatA X).rank:ℝ) / (d:ℝ)^2 * ∑ v, ∑ u, ‖X (layout d (w,v,u))‖^2 := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have a : (block X w).rank ≤ (flatA X).rank := sub_rank _ _ _
  have ha := (trace_bound (block X w)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr a) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  simp only [PQ_entry,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq',mem_univ, if_true,sum_const,card_univ,nsmul_eq_mul,Vertex,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,norm_smul,Real.norm_of_nonneg (by positivity :
      (0:ℝ) ≤ (d:ℝ)⁻¹*(d:ℝ)⁻¹)]
  rw [mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left ha (by positivity :
    (0:ℝ) ≤ (d:ℝ)*d*((d:ℝ)⁻¹*(d:ℝ)⁻¹)^2)).trans
  change _ ≤ _ * (∑ v, ∑ u, ‖block X w u v‖^2)
  apply le_of_eq;field_simp

theorem proj_energy (X : Tensor F d) :
    ‖P F d (Q F d X)‖^2 ≤ ((flatA X).rank:ℝ) / (d:ℝ)^2 * ‖X‖^2 := by
  have idn (Y : Tensor F d) : ‖Y‖^2 = ∑ w, ∑ v, ∑ u, ‖Y (layout d (w,v,u))‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,← (layout d).sum_comp (fun p => ‖Y p‖^2),
      Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [idn,idn X,mul_sum]
  exact sum_le_sum fun w _ => block_energy X w
end FourCycle
end

/- ===== Reduction.lean ===== -/
noncomputable section
namespace FourCycle
open Real
variable {F : Type} [RCLike F] {d : ℕ}

/-- Reflection fixing vertices 1 and 3. Reverse the order of legs at each vertex. -/
def reflIdx (d : ℕ) : Equiv.Perm (Index d) where
  toFun p := ((p.1.1.swap,p.2.2.swap),(p.2.1.swap,p.1.2.swap))
  invFun p := ((p.1.1.swap,p.2.2.swap),(p.2.1.swap,p.1.2.swap))
  left_inv := by intro; rfl
  right_inv := by intro; rfl
def reflOp (F : Type) [RCLike F] (d : ℕ) : Op F d := twist (reflIdx d) (fun _ => 1)
def revSide (d : ℕ) : Equiv.Perm (Side d) :=
  (Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _)
lemma reflA (X : Tensor F d) : (flatA (reflOp F d X)).rank = (flatB X).rank := by
  have h : flatA (reflOp F d X) = (flatB X).submatrix (revSide d)
      ((revSide d).trans (Equiv.prodComm _ _)) := by
    ext i j
    exact one_mul _
  rw [h,Matrix.rank_submatrix]
lemma reflB (X : Tensor F d) : (flatB (reflOp F d X)).rank = (flatA X).rank := by
  have h : flatB (reflOp F d X) = (flatA X).submatrix (revSide d)
      ((revSide d).trans (Equiv.prodComm _ _)) := by
    ext i j;exact one_mul _
  rw [h,Matrix.rank_submatrix]
lemma reflD (X : Tensor F d) : (flatD (reflOp F d X)).rank = (flatD X).rank := by
  have h : flatD (reflOp F d X) = (flatD X).submatrix (revSide d)
      ((revSide d).trans (Equiv.prodComm _ _)) := by
    ext i j;exact one_mul _
  rw [h,Matrix.rank_submatrix]
lemma reflT : reflOp F d (cycle F d) = cycle F d := by
  ext ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,⟨⟨c,e⟩,⟨l,r⟩⟩⟩
  change 1 * (if i=r ∧ l=e ∧ c=b ∧ a=j then (1:F) else 0) =
      if j=a ∧ b=c ∧ e=l ∧ r=i then 1 else 0
  simp only [one_mul]; congr 1; exact propext (by aesop)
lemma reflNorm (X : Tensor F d) : ‖reflOp F d X‖ = ‖X‖ :=
  twist_iso _ _ (by simp) X

/-- The three-cut problem reduces to a two-cut approximation whenever the
first component is small. This lemma has no ATG or averaging assumptions. -/
theorem reduce_pair [NeZero d] (A B D : Tensor F d) (ε L : ℝ) (k : ℕ)
    (he : ‖cycle F d - (A+B+D)‖ ≤ ε * ‖cycle F d‖) (hε : ε ≤ 1)
    (small : ‖A‖ ≤ L * ‖cycle F d‖)
    (rankA : ((flatA A).rank:ℝ) * 4^k ≤ (d:ℝ)^2) :
    ∃ U V : Tensor F d, (flatB U).rank ≤ (k+1)*(flatB B).rank ∧
      (flatD V).rank ≤ ((2*k+1)*4^k)*(flatD D).rank ∧
      ‖cycle F d - (U+V)‖ ≤ (ε + ((12*(k:ℝ)+9)/2^k)*(1+L))*‖cycle F d‖ := by
  let T := cycle F d
  let E := T - (A+B+D)
  let X := E + A
  let S : Op F d := (P F d).comp (Q F d)
  have hS : ‖S E‖ ≤ ‖E‖ :=
    (mean_contract G Giso _).trans (mean_contract H Hiso _)
  have hA : ‖S A‖ ≤ (2:ℝ)⁻¹^k * ‖A‖ := by
    have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, inv_pow, inv_pow,← pow_mul,mul_comm k, pow_mul,show (2:ℝ)^2=4 by norm_num]
    apply (proj_energy A).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact rankA
  obtain ⟨R,rf,rb,rd,re⟩ := available X k
  refine ⟨R B,R D,rb B,rd D,?_⟩
  have hx : X = T - (B+D) := by unfold X E; abel
  have hx' : R X = T - (R B + R D) := by rw [hx,map_sub,map_add,show R T = T from rf]
  change ‖T - (R B + R D)‖ ≤ _
  rw [← hx']
  have h1 : ‖X‖ ≤ (1+L)*‖T‖ := by
    rw [add_mul,one_mul]
    exact (norm_add_le E A).trans (add_le_add
      (he.trans (mul_le_of_le_one_left (norm_nonneg _) hε)) small)
  have h2 : ‖S X‖ ≤ ε*‖T‖ + (2:ℝ)⁻¹^k*(L*‖T‖) := by
    unfold X;rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hS.trans he)
      (hA.trans (mul_le_mul_of_nonneg_left small (by positivity))))
  have h3 := re.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have add := norm_add_le (R X - S X) (S X)
  rw [sub_add_cancel] at add
  apply (add.trans (add_le_add h3 h2)).trans
  change _ ≤ (ε + ((12*(k:ℝ)+9)/2^k)*(1+L))*‖T‖
  rw [inv_pow]
  have h0 : 0 ≤ (2^k:ℝ)⁻¹*‖T‖ := by positivity
  simp only [div_eq_mul_inv]
  linarith only [h0]
end FourCycle
end

/- ===== Scales.lean ===== -/

noncomputable section
namespace FourCycle
open Filter Topology Real

def alpha : ℝ := (2+√3-18/5)/2

theorem alpha_bounds : 0.06602540378 < alpha ∧ alpha < 0.06602540379 := by
  unfold alpha
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have g := Real.sqrt_nonneg 3
  constructor
  · by_contra! e
    nlinarith only [h,g,e, mul_self_le_mul_self g
      (show √3 ≤ 1.73205080756 by linarith)]
  · by_contra! e
    nlinarith only [h,g,e, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1.73205080758)
      (show 1.73205080758 ≤ √3 by linarith)]

lemma eventually_rpow_ge (t : ℝ) (ht : 0 < t) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C ≤ (d:ℝ)^t := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((max 0 C) ^ t⁻¹))
  filter_upwards [h] with d hd
  exact (le_max_right 0 C).trans
    ((Real.rpow_inv_rpow (le_max_left 0 C) ht.ne').ge.trans
      (Real.rpow_le_rpow (by positivity) hd ht.le))

lemma overhead (t : ℝ) (ht : 0 < t) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, (2:ℝ)^k ≤ d → 12*(k:ℝ)+9 ≤ (d:ℝ)^t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) ht)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/21 by norm_num)))
  filter_upwards [eventually_rpow_ge t ht (12*N+9)] with d hd
  intro k hk
  rcases le_or_gt k N with hkn|hkn
  · exact le_trans (by have : (k:ℝ) ≤ N := by exact_mod_cast hkn
                       linarith) hd
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h1 := hN k hkn.le
  simp only [pow_one, div_lt_iff₀ (by positivity : 0 < ((2:ℝ)^t)^k)] at h1
  have h2 : ((2:ℝ)^t)^k ≤ (d:ℝ)^t := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm t, Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hk ht.le
  linarith

/-- The two margins left after integer rounding and the extra rank factors. -/
lemma choose_margins {b : ℝ} (hb : 0 ≤ b) (ha : b < alpha) :
    ∃ t s u v : ℝ, 0 < t ∧ 0 < s ∧ s ≤ 1 ∧ s = b+3*t ∧ 1+t+2*s ≤ 2 ∧
      0 < u ∧ 0 < v ∧ u^2+v^2=4 ∧ 1+2*t ≤ u-t ∧ 18/5+2*s+2*t ≤ 2+v-t := by
  let t := (alpha-b)/12
  let s := b+3*t
  let u := 1+3*t
  let v := √(4-u^2)
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ 1/100 := by unfold t; linarith [alpha_bounds.2]
  have hv : 0 < 4-u^2 := by unfold u; nlinarith
  have hv2 : v^2 = 4-u^2 := Real.sq_sqrt hv.le
  have hv' : 0 < v := Real.sqrt_pos.2 hv
  have hv3 : √3-4*t ≤ v := by
    have aux : (17:ℝ)/10 ≤ √3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    apply le_of_sq_le_sq _ hv'.le
    rw [hv2]
    unfold u
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      mul_le_mul_of_nonneg_right aux ht.le, mul_le_mul_of_nonneg_right ht' ht.le, ht]
  refine ⟨t,s,u,v,ht,by unfold s; positivity,?_,rfl,?_,by unfold u; positivity,
    hv',by linarith,?_,?_⟩
  · unfold s; linarith [alpha_bounds.2]
  · unfold s; linarith [alpha_bounds.2]
  · unfold u; linarith
  · have rel : 12*t = (2+√3-18/5)/2 - b := by unfold t alpha; ring
    unfold s; linarith only [rel,ht,hv3]


/-- A dyadic approximation budget whose linear prefactor is negligible. -/
theorem select_budget {t s b ε η : ℝ} (ht : 0 < t) (hs : 0 < s) (hs' : s ≤ 1)
    (hb : 0 ≤ b) (hrel : s = b+3*t) (hε : ε < η) :
    ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, 12*(k:ℝ)+9 ≤ (d:ℝ)^t ∧
      (4:ℝ)^k ≤ (d:ℝ)^(2*s) ∧
      ε + ((12*(k:ℝ)+9)/2^k)*(1+(d:ℝ)^b) < η := by
  filter_upwards [eventually_ge_atTop 1,overhead t ht,
    eventually_rpow_ge (2*t) (by positivity) (5/(η-ε))] with d hd hg he
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (Real.one_le_rpow h1 hs.le)
    (by norm_num : (1:ℝ)<2)
  have ho := hg k (hk.trans ((Real.rpow_le_rpow_of_exponent_le h1 hs').trans
    (Real.rpow_one (d:ℝ)).le))
  refine ⟨k,ho,?_,?_⟩
  · rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 k,pow_mul,
      mul_comm (2:ℝ) s, Real.rpow_mul hp.le, Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) hk _
  · have diff : 0 < η-ε := by linarith
    have h5 := (div_le_iff₀ diff).1 he
    have h4 : 4*((d:ℝ)^(t+b)) < (η-ε)*(d:ℝ)^s := by
      rw [show s = (t+b)+2*t by linarith, Real.rpow_add hp (t+b)]
      have h4' : 4 < (d:ℝ)^(2*t) * (η-ε) := by linarith
      linarith only [mul_lt_mul_of_pos_right h4' (by positivity : 0 < (d:ℝ)^(t+b))]
    rw [pow_succ] at hk'
    have upper := h4.trans (mul_lt_mul_of_pos_left hk' diff)
    have hh : (12*(k:ℝ)+9)*(1+(d:ℝ)^b) ≤ (d:ℝ)^t*(2*(d:ℝ)^b) :=
      mul_le_mul ho (by linarith [Real.one_le_rpow h1 hb]) (by positivity) (by positivity)
    rw [Real.rpow_add hp] at upper
    rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    linarith only [hh,upper]

lemma budget_bounds {t s u v x a m n : ℝ} {k : ℕ}
    (hx : 1 ≤ x) (hk : 12*(k:ℝ)+9 ≤ x^t) (hk' : (4:ℝ)^k ≤ x^(2*s))
    (hs : 1+t+2*s ≤ 2) (hu : 1+2*t ≤ u-t) (hv : 18/5+2*s+2*t ≤ 2+v-t)
    (ha : a ≤ x^(1+t)) (hm : m ≤ x^(1+t)) (hn : n ≤ x^(18/5+t)) :
    a*4^k ≤ x^2 ∧ ((k:ℝ)+1)*m ≤ x^(u-t) ∧
    ((2*(k:ℝ)+1)*4^k)*n ≤ x^(2+v-t) := by
  have hp : 0 < x := by linarith
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul ha hk' (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hp, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx hs
  · have hh : (k:ℝ)+1 ≤ x^t := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (k:ℝ)+1)).trans
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ x^(1+t))).trans
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · have hh : 2*(k:ℝ)+1 ≤ x^t := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hhh := mul_le_mul hh hk' (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2*(k:ℝ)+1)*4^k)).trans
    apply (mul_le_mul_of_nonneg_right hhh (by positivity : 0 ≤ x^(18/5+t))).trans
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end FourCycle
end

/- ===== Direction.lean ===== -/
noncomputable section
namespace FourCycle
open Filter Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}

abbrev PlaneVec := ℝ × ℝ
def unitDir (p : PlaneVec) : Prop := p.1^2+p.2^2=1
def length2D (p : PlaneVec) : ℝ := √(p.1^2+p.2^2)

/-- A cut of positive rank has logarithmic gap at least t.
A zero component contributes no restriction. -/
def hasGap (d r : ℕ) (L t : ℝ) : Prop :=
  0 < r → t ≤ L - Real.log (r:ℝ) / Real.log (d:ℝ)

/-- External input. A weakened equal-label specialization of Zhu, Ren and Liu,
arXiv:2612.31998v1, Lemma 2.1 and Corollary 7.2, equation (7.5).
The four unit vectors are the odd-vertex terminals of edges 41, 12, 23, 34.
The constants use at most two active terms, total edge weight four and
planar width at most four. This proposition is an argument, never an axiom. -/
def Directional72 (F : Type) [RCLike F] : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a b c e : PlaneVec,
    unitDir a → unitDir b → unitDir c → unitDir e →
    ∀ t : ℝ, 0 < t → ∀ U V : Tensor F d, U + V ≠ 0 →
    hasGap d (flatB U).rank (length2D (b-e)) t →
    hasGap d (flatD V).rank (length2D (a+b+c+e)) t →
    ‖⟪cycle F d,U+V⟫_F‖^2 ≤
      (2/(d:ℝ)^(t^2/16)) * (‖cycle F d‖ * ‖U+V‖)^2

theorem terminal_placement {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : u^2+v^2=4) :
    ∃ a b c e : PlaneVec, unitDir a ∧ unitDir b ∧ unitDir c ∧ unitDir e ∧
      length2D (b-e) = u ∧ length2D (a+b+c+e) = 2+v := by
  refine ⟨(1,0),(v/2,u/2),(1,0),(v/2,-u/2),?_,?_,?_,?_,?_,?_⟩
  · norm_num [unitDir]
  · unfold unitDir; dsimp; nlinarith
  · norm_num [unitDir]
  · unfold unitDir; dsimp; nlinarith
  · simp only [length2D,Prod.fst_sub,Prod.snd_sub]
    rw [show (v/2-v/2)^2+(u/2- -u/2)^2 = u^2 by ring, Real.sqrt_sq hu.le]
  · simp only [length2D,Prod.fst_add,Prod.snd_add]
    rw [show (1+v/2+1+v/2)^2+(0+u/2+0+ -u/2)^2 = (2+v)^2 by ring,
      Real.sqrt_sq (by positivity)]

lemma gap_of_rank {r : ℕ} {L t : ℝ} (hd : 2 ≤ d)
    (hr : (r:ℝ) ≤ (d:ℝ)^(L-t)) : hasGap d r L t := by
  intro hp
  have hn : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have h := Real.log_le_log (by exact_mod_cast hp : 0 < (r:ℝ)) hr
  rw [Real.log_rpow (by linarith : (0:ℝ)<d)] at h
  linarith only [(div_le_iff₀ (Real.log_pos hn)).2 h]

lemma placed_correlation (ext72 : Directional72 F) (hd : 2 ≤ d)
    {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : u^2+v^2=4) (ht : 0 < t)
    (U V : Tensor F d)
    (hb : ((flatB U).rank:ℝ) ≤ (d:ℝ)^(u-t))
    (hh : ((flatD V).rank:ℝ) ≤ (d:ℝ)^(2+v-t)) :
    ‖⟪cycle F d,U+V⟫_F‖^2 ≤
      (2/(d:ℝ)^(t^2/16)) * (‖cycle F d‖ * ‖U+V‖)^2 := by
  by_cases hz : U+V=0
  · simp [hz]
  obtain ⟨a,b,c,e,ha,hb',hc',he,hs,hl⟩ := terminal_placement hu hv hc
  apply ext72 d hd a b c e ha hb' hc' he t ht U V hz
  · rw [hs]; exact gap_of_rank hd hb
  · rw [hl]; exact gap_of_rank hd hh

/-- The distance argument does not divide by the norm of the approximant. -/
lemma cosine_floor (T Y : Tensor F d) {η w : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (hw : w ≤ 1-η^2) (hc : ‖⟪T,Y⟫_F‖^2 ≤ w*(‖T‖*‖Y‖)^2) :
    η * ‖T‖ ≤ ‖T-Y‖ := by
  have hp : 0 ≤ 1-η^2 := by nlinarith
  have h : ‖⟪T,Y⟫_F‖ ≤ √(1-η^2)*‖T‖*‖Y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_assoc,mul_pow,Real.sq_sqrt hp]
    exact hc.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  have res := corr_to_distance T Y _ h
  rw [Real.sq_sqrt hp, sub_sub_cancel,Real.sqrt_sq hη] at res
  exact res

theorem eventual_distance (ext72 : Directional72 F)
    {η t u v : ℝ} (hη : 0 ≤ η) (hη' : η < 1) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (hc : u^2+v^2=4) :
    ∀ᶠ d : ℕ in atTop, ∀ U V : Tensor F d,
      ((flatB U).rank:ℝ) ≤ (d:ℝ)^(u-t) →
      ((flatD V).rank:ℝ) ≤ (d:ℝ)^(2+v-t) →
      η * ‖cycle F d‖ ≤ ‖cycle F d - (U+V)‖ := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_rpow_ge (t^2/16) (by positivity) (2/(1-η^2))] with d hd hw
  intro U V hb hh
  apply cosine_floor _ _ hη hη' _ (placed_correlation ext72 hd hu hv hc ht U V hb hh)
  have h1 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (by nlinarith : 0 < 1-η^2)).1 hw
end FourCycle
end

/- ===== Conclusion.lean ===== -/

noncomputable section
namespace FourCycle
open Filter Real
variable {F : Type} [RCLike F] {d : ℕ}

/-- Match the two adjacent components by a reflection of the cycle. -/
lemma orient_triple (A B D : Tensor F d) (r n L ε : ℝ)
    (ha : ((flatA A).rank:ℝ) ≤ r) (hb : ((flatB B).rank:ℝ) ≤ r)
    (hh : ((flatD D).rank:ℝ) ≤ n)
    (he : ‖cycle F d - (A+B+D)‖ ≤ ε * ‖cycle F d‖)
    (hs : min ‖A‖ ‖B‖ ≤ L) :
    ∃ A' B' D' : Tensor F d, ((flatA A').rank:ℝ) ≤ r ∧ ((flatB B').rank:ℝ) ≤ r ∧
      ((flatD D').rank:ℝ) ≤ n ∧ ‖cycle F d - (A'+B'+D')‖ ≤ ε * ‖cycle F d‖ ∧
      ‖A'‖ ≤ L := by
  rcases min_le_iff.mp hs with h|h
  · exact ⟨A,B,D,ha,hb,hh,he,h⟩
  · refine ⟨reflOp F d B,reflOp F d A,reflOp F d D,?_,?_,?_,?_,?_⟩
    · rwa [reflA]
    · rwa [reflB]
    · rwa [reflD]
    · rw [← reflNorm (cycle F d - (A+B+D)),map_sub,map_add,map_add,reflT,
        add_comm (reflOp F d A) _] at he
      exact he
    · rwa [reflNorm]

/-- Unconditional reduction for every exponent below alpha. Smallness on
either adjacent cut would produce a two-term approximation with strict
simultaneous slack in the two directional budgets. No correlation estimate
is used to prove this theorem. -/
theorem small_to_two (F : Type) [RCLike F] {β ε η : ℝ}
    (hβ : β < alpha) (hε : ε < η) (hη : η < 1) :
    ∃ t u v : ℝ, 0 < t ∧ 0 < u ∧ 0 < v ∧ u^2+v^2=4 ∧
      ∀ᶠ d : ℕ in atTop, ∀ A B D : Tensor F d,
      ((flatA A).rank:ℝ) ≤ (d:ℝ)^(1+t) →
      ((flatB B).rank:ℝ) ≤ (d:ℝ)^(1+t) →
      ((flatD D).rank:ℝ) ≤ (d:ℝ)^(18/5+t) →
      ‖cycle F d - (A+B+D)‖ ≤ ε * ‖cycle F d‖ →
      min ‖A‖ ‖B‖ ≤ (d:ℝ)^β * ‖cycle F d‖ →
      ∃ U V : Tensor F d, ((flatB U).rank:ℝ) ≤ (d:ℝ)^(u-t) ∧
        ((flatD V).rank:ℝ) ≤ (d:ℝ)^(2+v-t) ∧
        ‖cycle F d - (U+V)‖ < η * ‖cycle F d‖ := by
  let b := max 0 β
  have hb : 0 ≤ b := le_max_left _ _
  have hb' : b < alpha := max_lt (by linarith [alpha_bounds.1]) hβ
  obtain ⟨t,s,u,v,ht,hs,hs',hrel,hcut,hu,hv,hc,hu',hv'⟩ := choose_margins hb hb'
  refine ⟨t,u,v,ht,hu,hv,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    select_budget ht hs hs' hb hrel hε] with d hd hbudget
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  haveI : NeZero d := ⟨by omega⟩
  have hT := norm_pos_iff.2 (cycle_ne_zero F (show 0 < d from hd))
  obtain ⟨k,hk,hk',hkε⟩ := hbudget
  intro A B D ha hm hn he hsmall
  obtain ⟨X,Y,Z,hx,hy,hz,he',hl⟩ := orient_triple A B D _ _ _ _ ha hm hn he hsmall
  have hl' := hl.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hd1 (show β ≤ b from le_max_right _ _)) hT.le)
  obtain ⟨rA,rB,rD⟩ := budget_bounds hd1 hk hk' hcut hu' hv' hx hy hz
  obtain ⟨U,V,hU,hV,hUV⟩ := reduce_pair X Y Z ε ((d:ℝ)^b) k he' (hε.trans hη).le hl' rA
  refine ⟨U,V,?_,?_,hUV.trans_lt (mul_lt_mul_of_pos_right hkε hT)⟩
  · exact le_trans (by exact_mod_cast hU) rB
  · exact le_trans (by exact_mod_cast hV) rD

/-- The rank slack and the dimension cutoff are chosen before the tensors. -/
theorem uniform_necessity (ext72 : Directional72 F) {β ε : ℝ}
    (hβ : β < alpha) (hε : 0 ≤ ε) (hε' : ε < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ d : ℕ in atTop, ∀ A B D : Tensor F d,
      ((flatA A).rank:ℝ) ≤ (d:ℝ)^(1+t) →
      ((flatB B).rank:ℝ) ≤ (d:ℝ)^(1+t) →
      ((flatD D).rank:ℝ) ≤ (d:ℝ)^(18/5+t) →
      ‖cycle F d - (A+B+D)‖ ≤ ε * ‖cycle F d‖ →
      (d:ℝ)^β * ‖cycle F d‖ < min ‖A‖ ‖B‖ := by
  let η := (1+ε)/2
  have hmid : ε < η := by unfold η; linarith
  have hη : η < 1 := by unfold η; linarith
  obtain ⟨t,u,v,ht,hu,hv,hc,hr⟩ := small_to_two F hβ hmid hη
  refine ⟨t,ht,?_⟩
  filter_upwards [hr, eventual_distance ext72 (hε.trans hmid.le) hη ht hu hv hc]
    with d hred hdist
  intro A B D ha hb hh he
  by_contra! h
  obtain ⟨U,V,hU,hV,he'⟩ := hred A B D ha hb hh he h
  exact (hdist U V hU hV).not_gt he'

/-- Cancellation lower bound in sequence form. The only external theorem
required is the explicitly stated directional correlation input. -/
theorem necessary_exponent (ext72 : Directional72 F)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (A B D : ∀ d : ℕ, Tensor F d)
    (caps : ∀ t : ℝ, 0 < t → ∀ᶠ d : ℕ in atTop,
      ((flatA (A d)).rank:ℝ) ≤ (d:ℝ)^(1+t) ∧
      ((flatB (B d)).rank:ℝ) ≤ (d:ℝ)^(1+t) ∧
      ((flatD (D d)).rank:ℝ) ≤ (d:ℝ)^(18/5+t))
    (success : ∀ᶠ d : ℕ in atTop,
      ‖cycle F d - (A d+B d+D d)‖ ≤ ε * ‖cycle F d‖) :
    ∀ β : ℝ, β < alpha → ∀ᶠ d : ℕ in atTop,
      (d:ℝ)^β < min ‖A d‖ ‖B d‖ / ‖cycle F d‖ := by
  intro β hβ
  obtain ⟨t,ht,h⟩ := uniform_necessity ext72 hβ hε hε'
  filter_upwards [eventually_ge_atTop 1, h, caps t ht, success] with d hd hu hr he
  exact (lt_div_iff₀ (norm_pos_iff.2 (cycle_ne_zero F (show 0 < d from hd)))).2
    (hu (A d) (B d) (D d) hr.1 hr.2.1 hr.2.2 he)

end FourCycle
end

#print axioms FourCycle.proj_energy
#print axioms FourCycle.available
#print axioms FourCycle.reduce_pair
#print axioms FourCycle.alpha_bounds
#print axioms FourCycle.small_to_two
#print axioms FourCycle.terminal_placement
#print axioms FourCycle.eventual_distance
#print axioms FourCycle.uniform_necessity
#print axioms FourCycle.necessary_exponent

/- ===== FiniteExample.lean ===== -/

noncomputable section
namespace FourCycle
open Real
variable {F : Type} [RCLike F] {d : ℕ}

/- All finite comparisons below use rational arithmetic, with large exponents
kept symbolic. The constants concern rank caps, not a constructed tensor. -/
lemma dyadic_budget {x y z : ℝ} (hx : x = (2:ℝ)^100000) (n : ℕ)
    (h : (n:ℝ) + 100000*y ≤ 100000*z) : (2:ℝ)^n*x^y ≤ x^z := by
  rw [hx,← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_natCast (2:ℝ) n,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num only [Nat.cast_ofNat];exact h

lemma finite_loss {x : ℝ} (hx : x = (2:ℝ)^100000) :
    2/x^((0.0158:ℝ)^2/16) ≤ 1-(0.53:ℝ)^2 := by
  have h1 : (14:ℝ)/5 ≤ (2:ℝ)^((3:ℝ)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_two ((2:ℝ)^((3:ℝ)/2)),← Real.rpow_mul (by norm_num),
      show ((3:ℝ)/2)*2 = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have h2 : (2:ℝ)^((3:ℝ)/2) ≤ x^((0.0158:ℝ)^2/16) := by
    rw [hx,← Real.rpow_natCast_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
  have h3 := h1.trans h2
  rw [div_le_iff₀ (by linarith : 0 < x^((0.0158:ℝ)^2/16))]
  linarith

lemma finite_error (n k : ℕ) (hk : k = n+25) (hb : 12*(k:ℝ)+9 ≤ 64000) :
    (1:ℝ)/2 + ((12*(k:ℝ)+9)/2^k)*(1+(2:ℝ)^n) < 0.53 := by
  have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h2 := mul_le_mul hb (by linarith : 1+(2:ℝ)^n ≤ 2*2^n)
    (by positivity) (by norm_num)
  rw [div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity),
    show (2:ℝ)^k = 2^n*2^25 by rw [hk,pow_add]]
  linarith only [h1,h2]

lemma finite_budgets {x a b c : ℝ} (hx : x = (2:ℝ)^100000)
    (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x^((18:ℝ)/5)) :
    a*(4:ℝ)^5325 ≤ x^2 ∧
    ((↑(5325:ℕ):ℝ)+1)*b ≤ x^((1.016:ℝ)-0.0158) ∧
    ((2*(↑(5325:ℕ):ℝ)+1)*4^5325)*c ≤ x^((2:ℝ)+√(4-1.016^2)-0.0158) := by
  have hp : 0 < x := by rw [hx]; positivity
  have hf : (4:ℝ)^5325 = 2^10650 := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  have hv : (1.7226:ℝ) ≤ √(4-1.016^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_,?_,?_⟩
  · have h := dyadic_budget (y:=1) (z:=2) hx 10650 (by norm_num)
    rw [Real.rpow_one,Real.rpow_two] at h
    rw [hf,mul_comm]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans h
  · have h := dyadic_budget (y:=1) (z:=1.016-0.0158) hx 13 (by norm_num)
    rw [Real.rpow_one] at h
    apply le_trans _ h
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  · have h := dyadic_budget (y:=18/5) (z:=2+√(4-1.016^2)-0.0158) hx (14+10650)
      (by push_cast; linarith)
    rw [pow_add] at h
    rw [hf]
    apply le_trans _ h
    apply (mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ (2*(↑(5325:ℕ):ℝ)+1)*2^10650)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
end FourCycle
end

noncomputable section
namespace FourCycle
open Real
variable {F : Type} [RCLike F] {d : ℕ}

/-- Same fixed dimension, ranks and tolerance as page 6 of the supplied note.
With k = 5325, the telescoping argument gives a stronger numerical bound. -/
theorem finite_5300 (ext72 : Directional72 F) (hd : d = 2^100000)
    (A B D : Tensor F d)
    (ha : (flatA A).rank ≤ d) (hb : (flatB B).rank ≤ d)
    (hc : ((flatD D).rank:ℝ) ≤ (d:ℝ)^((18:ℝ)/5))
    (he : ‖cycle F d - (A+B+D)‖ ≤ (1:ℝ)/2 * ‖cycle F d‖) :
    (2:ℝ)^5300 < min ‖A‖ ‖B‖ / ‖cycle F d‖ := by
  have hn : 2 ≤ d := by
    rw [hd]
    exact (pow_one (2:ℕ)).ge.trans (pow_le_pow_right₀ (by decide) (by decide : 1 ≤ 100000))
  have hx : (d:ℝ) = 2^100000 := by rw [hd, Nat.cast_pow,Nat.cast_ofNat]
  haveI : NeZero d := ⟨by omega⟩
  have hT := norm_pos_iff.2 (cycle_ne_zero F (show 0 < d by omega))
  rw [lt_div_iff₀ hT]
  by_contra! hs
  obtain ⟨X,Y,Z,h1,h2,h3,h4,h5⟩ := orient_triple A B D d _ _ _
    (by exact_mod_cast ha) (by exact_mod_cast hb) hc he hs
  obtain ⟨rA,rB,rD⟩ := finite_budgets hx h1 h2 h3
  obtain ⟨U,V,hU,hV,hUV⟩ := reduce_pair X Y Z (1/2) ((2:ℝ)^5300)
    5325 h4 (by norm_num) h5 rA
  have hB := le_trans (by exact_mod_cast hU : ((flatB U).rank:ℝ) ≤
    ((↑(5325:ℕ):ℝ)+1)*((flatB Y).rank:ℝ)) rB
  have hD := le_trans (by exact_mod_cast hV : ((flatD V).rank:ℝ) ≤
    ((2*(↑(5325:ℕ):ℝ)+1)*4^5325)*((flatD Z).rank:ℝ)) rD
  have hv : (0:ℝ) < 4 - 1.016^2 := by norm_num
  have cor := placed_correlation ext72 hn (u:=1.016) (v:=√(4-1.016^2)) (t:=0.0158)
    (by norm_num) (Real.sqrt_pos.2 hv) (by rw [Real.sq_sqrt hv.le];ring)
    (by norm_num) U V hB hD
  have hdist := cosine_floor _ _ (by norm_num : (0:ℝ) ≤ 0.53)
    (by norm_num) (finite_loss hx) cor
  have err := finite_error 5300 5325 rfl (by norm_num)
  exact hdist.not_gt (hUV.trans_lt (mul_lt_mul_of_pos_right err hT))

theorem manuscript_4991 (ext72 : Directional72 F) (hd : d = 2^100000)
    (A B D : Tensor F d)
    (ha : (flatA A).rank ≤ d) (hb : (flatB B).rank ≤ d)
    (hc : ((flatD D).rank:ℝ) ≤ (d:ℝ)^((18:ℝ)/5))
    (he : ‖cycle F d - (A+B+D)‖ ≤ (1:ℝ)/2 * ‖cycle F d‖) :
    (2:ℝ)^4991 < min ‖A‖ ‖B‖ / ‖cycle F d‖ :=
  lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by decide : 4991 ≤ 5300))
    (finite_5300 ext72 hd A B D ha hb hc he)
end FourCycle
end
#print axioms FourCycle.finite_5300
#print axioms FourCycle.manuscript_4991

/- ===== HubGeometry.lean ===== -/
noncomputable section
namespace FourCycle
open Real
variable {p q z : PlaneVec} {d r : ℕ}

def pairDot (p q : PlaneVec) : ℝ := p.1*q.1 + p.2*q.2

lemma len_sq (p : PlaneVec) : length2D p ^ 2 = pairDot p p :=
  Real.sq_sqrt (by positivity : 0 ≤ p.1^2+p.2^2) |>.trans (by unfold pairDot; ring)

lemma len_pos (p : PlaneVec) : 0 ≤ length2D p := Real.sqrt_nonneg _

lemma unit_neg (h : unitDir p) : unitDir (-p) := by
  simp only [unitDir,Prod.fst_neg,Prod.snd_neg,neg_sq]; exact h

lemma len_minus (p : PlaneVec) : length2D (-p) = length2D p := by
  simp only [length2D,Prod.fst_neg,Prod.snd_neg,neg_sq]

lemma unit_len (h : unitDir p) : length2D p = 1 := by
  unfold length2D; rw [show p.1^2+p.2^2=1 from h,Real.sqrt_one]

lemma len_scale (h : unitDir p) {s : ℝ} (hs : 0 ≤ s) :
    length2D (s • p) = s := by
  have e : length2D (s • p)^2 = s^2 := by
    rw [len_sq]; simp only [pairDot, Prod.smul_fst, Prod.smul_snd,smul_eq_mul]
    unfold unitDir at h
    linear_combination s^2*h
  exact (sq_eq_sq₀ (len_pos _) hs).mp e

lemma normalize_hub (p : PlaneVec) (hp : 0 < length2D p) :
    ∃ z : PlaneVec, unitDir z ∧ pairDot p z = length2D p := by
  let m := length2D p
  have h : p.1^2+p.2^2=m^2 := by
    unfold m;rw [len_sq];unfold pairDot;ring
  have hm : m ≠ 0 := hp.ne'
  refine ⟨(p.1/m,p.2/m),?_,?_⟩
  · change (p.1/m)^2+(p.2/m)^2=1
    rw [div_pow,div_pow,← add_div,h,div_self (by positivity)]
  · change p.1*(p.1/m)+p.2*(p.2/m)=m
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sq,← sq,h,sq,mul_div_cancel_right₀ _ hm]

/-- Unit vector estimate from the tangent to the square root at one. -/
lemma one_leg (p w : PlaneVec) (h : unitDir p) :
    length2D (p-w) ≤ 1-pairDot p w + length2D w^2/2 := by
  have idn : length2D (p-w)^2 = 1-2*pairDot p w + length2D w^2 := by
    rw [len_sq,len_sq]
    simp only [pairDot,Prod.fst_sub,Prod.snd_sub]
    unfold unitDir at h; linarith only [h]
  nlinarith only [idn,sq_nonneg (length2D (p-w)-1)]

lemma len_triangle (p q : PlaneVec) : length2D (p+q) ≤ length2D p + length2D q := by
  have hc : pairDot p q ≤ length2D p * length2D q := by
    apply le_of_sq_le_sq _ (mul_nonneg (len_pos p) (len_pos q))
    rw [mul_pow,len_sq,len_sq];unfold pairDot
    nlinarith only [sq_nonneg (p.1*q.2-p.2*q.1)]
  apply le_of_sq_le_sq _ (add_nonneg (len_pos p) (len_pos q))
  rw [add_sq,len_sq,len_sq,len_sq]
  simp only [pairDot,Prod.fst_add,Prod.snd_add] at *
  linarith only [hc]

lemma max_lengths {a b c e : PlaneVec} (ha : unitDir a) (hb : unitDir b)
    (hc : unitDir c) (he : unitDir e) :
    length2D (b-e) ≤ 2 ∧ length2D (a+b+c+e) ≤ 4 := by
  rw [sub_eq_add_neg]
  constructor
  · linarith only [len_triangle b (-e),unit_len hb, unit_len (unit_neg he)]
  · linarith only [len_triangle (a+b+c) e,len_triangle (a+b) c,len_triangle a b,
      unit_len ha,unit_len hb,unit_len hc,unit_len he]

lemma rank_of_gap (hd : 2 ≤ d) {t L : ℝ} (h : hasGap d r L t) :
    (r:ℝ) ≤ (d:ℝ)^(L-t) := by
  have hn : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have hp : (0:ℝ) < d := by linarith
  by_cases hz : r = 0
  · rw [hz,Nat.cast_zero]; positivity
  have hr := Nat.pos_of_ne_zero hz
  apply (Real.log_le_log_iff (by exact_mod_cast hr) (by positivity)).mp
  rw [Real.log_rpow hp]
  apply (div_le_iff₀ (Real.log_pos hn)).mp
  linarith only [h hr]
end FourCycle
end

/- ===== Routing.lean ===== -/
noncomputable section
namespace FourCycle
open Finset Real
variable {F : Type} [RCLike F] {d : ℕ}

/-- Terminals in physical vertex order. Each vertex carries two legs. -/
abbrev Sites := Fin 4 → PlaneVec × PlaneVec
def siteList (a b c e : PlaneVec) : Sites := ![(a,b),(-b,-c),(c,e),(-e,-a)]
def vertexAt (p : Index d) : Fin 4 → Vertex d := ![p.1.1,p.1.2,p.2.1,p.2.2]
abbrev Mask := Fin 4 → Bool
def splitB : Mask := ![true,false,false,true]
def splitD : Mask := ![true,false,true,false]

/-- A local array can only read the input legs on its own side. -/
def reads (J : Mask) (b : Bool) (f : Index d → F) : Prop :=
  ∀ p q, (∀ i, J i = b → vertexAt p i = vertexAt q i) → f p = f q

/-- The two local arrays communicate one shared label of size r.
This definition is in coordinates and does not refer to matrix rank. -/
def routed (J : Mask) (r : ℕ) (X : Tensor F d) : Prop :=
  ∃ f g : Fin r → Index d → F, (∀ i, reads J true (f i)) ∧
    (∀ i, reads J false (g i)) ∧ ∀ p, X p = ∑ i, f i p * g i p

lemma rank_expansion {I : Type} [Fintype I] (M : Matrix I I F) :
    ∃ u v : Fin M.rank → I → F, ∀ i j, M i j = ∑ k, u k i * v k j := by
  classical
  let W := Submodule.span F (Set.range M.col)
  let x : I → W := fun i => ⟨M.col i,Submodule.subset_span (Set.mem_range_self i)⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  let b := Module.finBasis F W
  refine ⟨fun k i => (b k).val i,fun k j => b.repr (x j) k,?_⟩
  intro i j
  have h := congrArg (fun y : W => y.val i) (b.sum_repr (x j))
  dsimp only at h
  rw [Submodule.coe_sum,sum_apply] at h
  simpa only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using h.symm

theorem wireB (U : Tensor F d) : routed splitB (flatB U).rank U := by
  obtain ⟨f,g,h⟩ := rank_expansion (flatB U)
  refine ⟨fun i p => f i (p.1.1,p.2.2),fun i p => g i (p.1.2,p.2.1),?_,?_,?_⟩
  · intro i p q e
    exact congrArg (f i) (Prod.ext (e 0 rfl) (e 3 rfl))
  · intro i p q e
    exact congrArg (g i) (Prod.ext (e 1 rfl) (e 2 rfl))
  · intro p
    exact h (p.1.1,p.2.2) (p.1.2,p.2.1)

theorem wireD (V : Tensor F d) : routed splitD (flatD V).rank V := by
  obtain ⟨f,g,h⟩ := rank_expansion (flatD V)
  refine ⟨fun i p => f i (p.1.1,p.2.1),fun i p => g i (p.1.2,p.2.2),?_,?_,?_⟩
  · intro i p q e
    exact congrArg (f i) (Prod.ext (e 0 rfl) (e 2 rfl))
  · intro i p q e
    exact congrArg (g i) (Prod.ext (e 1 rfl) (e 3 rfl))
  · intro p
    exact h (p.1.1,p.2.1) (p.1.2,p.2.2)

lemma wire_positive {X : Tensor F d} {J : Mask} {r : ℕ} (h : routed J r X)
    (hx : X ≠ 0) : 0 < r := by
  by_contra! e
  have : r = 0 := by omega
  subst r
  obtain ⟨f,g,_,_,he⟩ := h
  apply hx
  ext p
  simp [he]

/-- Two hubs at x and y. Eight output wires of size d and one wire of size r. -/
def wireCost (d r : ℕ) (S : Sites) (J : Mask) (x y : PlaneVec) : ℝ :=
  (∑ i, (length2D ((S i).1 - if J i then x else y) +
         length2D ((S i).2 - if J i then x else y))) * Real.log d +
    length2D (x-y) * Real.log r

def flux (S : Sites) (J : Mask) : PlaneVec :=
  ∑ i, if J i then (S i).1+(S i).2 else 0

def balanced (S : Sites) : Prop := (∑ i, ((S i).1 + (S i).2)) = 0
def unitSites (S : Sites) : Prop := ∀ i, unitDir (S i).1 ∧ unitDir (S i).2

lemma cycle_sites (a b c e : PlaneVec) :
    balanced (siteList a b c e) ∧ flux (siteList a b c e) splitB = b-e ∧
    flux (siteList a b c e) splitD = a+b+c+e := by
  unfold balanced flux
  refine ⟨?_,?_,?_⟩ <;> simp [Fin.sum_univ_succ,siteList,splitB,splitD] <;> abel

lemma cycle_units {a b c e : PlaneVec}
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e) :
    unitSites (siteList a b c e) := by
  intro i
  fin_cases i
  · exact ⟨ha,hb⟩
  · exact ⟨unit_neg hb,unit_neg hc⟩
  · exact ⟨hc,he⟩
  · exact ⟨unit_neg he,unit_neg ha⟩
end FourCycle
end

/- ===== OneCut.lean ===== -/

noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}

lemma twist_inner (e : Equiv.Perm (Index d)) (a : Index d → F)
    (h : ∀ i, ‖a i‖ = 1) (X Y : Tensor F d) :
    ⟪twist e a X,twist e a Y⟫_F = ⟪X,Y⟫_F := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Fintype.sum_equiv e
  intro p
  change ⟪a p * X (e p),a p * Y (e p)⟫_F = _
  simp only [RCLike.inner_apply,map_mul]
  calc
    _ = (a p * (starRingEnd F) (a p)) *
        (Y (e p) * (starRingEnd F) (X (e p))) := by ring
    _ = _ := by rw [RCLike.mul_conj,h,RCLike.ofReal_one,one_pow,one_mul]

lemma mean_inner {I : Type} [Fintype I] [Nonempty I] (g : I → Op F d)
    (fix : ∀ i, g i (cycle F d) = cycle F d)
    (iso : ∀ i X Y, ⟪g i X,g i Y⟫_F = ⟪X,Y⟫_F) (X : Tensor F d) :
    ⟪cycle F d, mean g X⟫_F = ⟪cycle F d, X⟫_F := by
  have h (i : I) : ⟪cycle F d,g i X⟫_F = ⟪cycle F d,X⟫_F := by
    simpa only [fix] using iso i (cycle F d) X
  have he := congrArg (fun Z : Tensor F d => ⟪cycle F d,Z⟫_F) (mean_sum g X)
  dsimp only at he
  rw [inner_sum, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul F,inner_smul_right] at he
  simp only [h,sum_const,card_univ,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_pos.ne' :
    (Fintype.card I:F) ≠ 0) he.symm

/-- Exact one-cut energy bound for the adjacent cut. -/
theorem adjacent_overlap [NeZero d] (U : Tensor F d) :
    ‖⟪cycle F d,U⟫_F‖^2 ≤
      ((flatB U).rank:ℝ)/(d:ℝ)^2 * (‖cycle F d‖*‖U‖)^2 := by
  let X := reflOp F d U
  have hX : ⟪cycle F d,X⟫_F = ⟪cycle F d,U⟫_F := by
    have h : ⟪reflOp F d (cycle F d),X⟫_F = ⟪cycle F d,U⟫_F :=
      twist_inner _ _ (by simp) _ _
    rwa [reflT] at h
  have hPQ : ⟪cycle F d,P F d (Q F d X)⟫_F = ⟪cycle F d,U⟫_F := by
    unfold P Q
    rw [mean_inner G Gfix (fun _ => twist_inner _ _ (by intro i; simp [norm_mul])),
        mean_inner H Hfix (fun _ => twist_inner _ _ (by intro i; simp [norm_mul])),hX]
  rw [← hPQ]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (proj_energy X) (sq_nonneg _)).trans
  unfold X; rw [reflA,reflNorm,mul_pow];exact le_of_eq (by ring)

lemma diagonal_inner (V : Tensor F d) :
    ⟪cycle F d,V⟫_F = ∑ i, flatD V i (rotate d i) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (rearrange d),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have h (j : Side d) : cycle F d (rearrange d (i,j)) =
      if j=rotate d i then 1 else 0 := by
    rcases i with ⟨⟨a,b⟩,⟨c,e⟩⟩
    rcases j with ⟨⟨k,l⟩,⟨x,y⟩⟩
    exact diagonal_entry a b c e k l x y
  simp only [h,RCLike.inner_apply,apply_ite (starRingEnd F),map_one,map_zero,mul_ite,mul_one,mul_zero,
    Fintype.sum_ite_eq']
  rfl

theorem diagonal_overlap (V : Tensor F d) :
    ‖⟪cycle F d,V⟫_F‖^2 ≤ ((flatD V).rank:ℝ)*‖V‖^2 := by
  let M := (flatD V).submatrix (Equiv.refl _) (rotate d)
  have h : ∑ i, ∑ j, ‖M j i‖^2 = ‖V‖^2 := by
    rw [sum_comm,EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (rearrange d),
        Fintype.sum_prod_type (fun p : Index d => ‖V (rearrange d p)‖^2)]
    apply sum_congr rfl
    intro i _
    exact Fintype.sum_equiv (rotate d) _ _ (fun _ => rfl)
  have hh := trace_bound M
  rw [h,show M.rank = (flatD V).rank from Matrix.rank_submatrix _ _ _] at hh
  rw [diagonal_inner]
  exact hh
end FourCycle
end

/- ===== Interference.lean ===== -/
noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {t : ℝ} {a b c e : PlaneVec}

def target72 (t : ℝ) (U V : Tensor F d) : Prop :=
  ‖⟪cycle F d,U+V⟫_F‖^2 ≤ (2/(d:ℝ)^(t^2/16)) * (‖cycle F d‖*‖U+V‖)^2

def energyOK (t : ℝ) (U V : Tensor F d) : Prop :=
  ‖U‖^2+‖V‖^2 ≤ (d:ℝ)^(t-t^2/16)*‖U+V‖^2

theorem overlap_pair (hd : 2 ≤ d) (U V : Tensor F d)
    (hB : ((flatB U).rank:ℝ) ≤ (d:ℝ)^((2:ℝ)-t))
    (hD : ((flatD V).rank:ℝ) ≤ (d:ℝ)^((4:ℝ)-t)) :
    ‖⟪cycle F d,U+V⟫_F‖^2 ≤ (2/(d:ℝ)^t) * ‖cycle F d‖^2 * (‖U‖^2+‖V‖^2) := by
  haveI : NeZero d := ⟨by omega⟩
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Real.rpow_sub hp,Real.rpow_two] at hB
  rw [Real.rpow_sub hp,show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast] at hD
  have h1 := adjacent_overlap U
  have hB := div_le_div_of_nonneg_right hB (sq_nonneg (d:ℝ))
  have h1' := h1.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  rw [div_right_comm,div_self (by positivity),mul_pow] at h1'
  have h2 := (diagonal_overlap V).trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  rw [← target_norm_sq F d] at h2
  rw [inner_add_right]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  simp only [div_eq_mul_inv] at h1' h2 ⊢
  nlinarith only [h1',h2,sq_nonneg (‖⟪cycle F d,U⟫_F‖ - ‖⟪cycle F d,V⟫_F‖)]

/-- Unconditional. This includes cancellations by a polynomial factor. -/
theorem directional72_energy (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (U V : Tensor F d) (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (h : energyOK t U V) : target72 t U V := by
  have hn : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have hp : (0:ℝ) < d := by linarith
  obtain ⟨ub,ud⟩ := max_lengths ha hb hc he
  have h1 := (rank_of_gap hd hB).trans
    (Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_sub ub (le_refl t)))
  have h2 := (rank_of_gap hd hD).trans
    (Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_sub ud (le_refl t)))
  unfold target72
  apply (overlap_pair hd U V h1 h2).trans
  unfold energyOK at h
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 2/(d:ℝ)^t * ‖cycle F d‖^2)).trans
  rw [Real.rpow_sub hp, mul_pow]
  apply le_of_eq
  field_simp

lemma gap_upper {J : Mask} {r : ℕ} {X : Tensor F d} {L : ℝ} (hd : 2 ≤ d)
    (hr : routed J r X) (hg : hasGap d r L t) (h : X ≠ 0) : t ≤ L := by
  have h1 := wire_positive hr h
  have h2 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from h1)
  have h3 : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  exact (hg h1).trans (sub_le_self _ (div_nonneg
    (Real.log_nonneg h2) (Real.log_pos h3).le))

lemma no_cancellation (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (h : 0 ≤ ⟪U,V⟫_ℝ) : energyOK t U V := by
  obtain ⟨ub,ud⟩ := max_lengths ha hb hc he
  have hu : t ≤ 4 := by
    by_cases hU : U = 0
    · have hV : V ≠ 0 := by simpa [hU] using hne
      exact (gap_upper hd (wireD V) hD hV).trans ud
    · linarith [gap_upper hd (wireB U) hB hU]
  have hn : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hpow := Real.one_le_rpow hn (show 0 ≤ t-t^2/16 by nlinarith)
  unfold energyOK
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) hpow)
  rw [norm_add_sq_real];linarith

lemma trivial72 (U V : Tensor F d) (ht : (d:ℝ)^(t^2/16) ≤ 2) (hd : 2 ≤ d) :
    target72 t U V := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) ((le_div_iff₀ (by positivity)).2 (by simpa)))

end FourCycle
end

/- ===== Extreme.lean ===== -/
noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {t : ℝ} {a b c e : PlaneVec}

/-- A failure could only occur at large dimension, with two nonzero,
strongly opposed summands. The polynomial threshold is retained. -/
structure Extreme (t : ℝ) (U V : Tensor F d) : Prop where
  dim : 16 < d
  active : 2 < (d:ℝ)^(t^2/16)
  t_le : t ≤ 2
  left_ne : U ≠ 0
  right_ne : V ≠ 0
  energy : (d:ℝ)^(t-t^2/16)*‖U+V‖^2 < ‖U‖^2+‖V‖^2
  loss : 128*‖U+V‖^2 < ‖U‖^2+‖V‖^2
  angle : ⟪U,V⟫_ℝ < -(127/128:ℝ)*‖U‖*‖V‖

lemma strong_loss (hd : 2 ≤ d) (ht : 0 < t) (ht2 : t ≤ 2)
    (hpow : 2 < (d:ℝ)^(t^2/16)) :
    16 < d ∧ 128 < (d:ℝ)^(t-t^2/16) := by
  have hn : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : (0:ℝ) < d := by linarith
  have hpow' (k : ℕ) (hk : 0 < k) :
      (2:ℝ)^k < (d:ℝ)^(t^2/16*(k:ℝ)) := by
    rw [Real.rpow_mul_natCast hp.le]
    exact pow_lt_pow_left₀ hpow (by norm_num) hk.ne'
  constructor
  · have h := (hpow' 4 (by decide)).trans_le (Real.rpow_le_rpow_of_exponent_le
      hn (show t^2/16*(↑(4:ℕ):ℝ) ≤ 1 by push_cast; nlinarith))
    rw [Real.rpow_one] at h
    norm_num at h
    exact_mod_cast h
  · have h := (hpow' 7 (by decide)).trans_le (Real.rpow_le_rpow_of_exponent_le
      hn (show t^2/16*(↑(7:ℕ):ℝ) ≤ t-t^2/16 by push_cast; nlinarith))
    norm_num only [show (2:ℝ)^7=128 by norm_num] at h
    exact h

theorem failure_is_extreme (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (bad : ¬target72 t U V) : Extreme t U V := by
  have hp : 2 < (d:ℝ)^(t^2/16) :=
    lt_of_not_ge (fun h => bad (trivial72 U V h hd))
  have loss := lt_of_not_ge
    (fun h => bad (directional72_energy hd ha hb hc he U V hB hD h))
  have neg : ⟪U,V⟫_ℝ < 0 := lt_of_not_ge (fun h => loss.not_ge
    (no_cancellation hd ha hb hc he ht U V hne hB hD h))
  have hU : U ≠ 0 := by intro h; simp [h] at neg
  have hV : V ≠ 0 := by intro h; simp [h] at neg
  have ht2 := (gap_upper hd (wireB U) hB hU).trans (max_lengths ha hb hc he).1
  obtain ⟨h16,h128⟩ := strong_loss hd ht ht2 hp
  have h := (mul_le_mul_of_nonneg_right h128.le (sq_nonneg ‖U+V‖)).trans_lt loss
  refine ⟨h16,hp,ht2,hU,hV,loss,h,?_⟩
  rw [norm_add_sq_real] at h
  nlinarith only [h,sq_nonneg (‖U‖-‖V‖)]

theorem directional72_up_to_sixteen (hd : 2 ≤ d) (hs : d ≤ 16)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t) :
    target72 t U V := by
  by_contra bad
  exact (failure_is_extreme hd ha hb hc he ht U V hne hB hD bad).dim.not_ge hs

/-- Even in high dimension, this angle condition suffices. -/
theorem directional72_angle (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (h : -(127/128:ℝ)*‖U‖*‖V‖ ≤ ⟪U,V⟫_ℝ) : target72 t U V := by
  by_contra bad
  exact (failure_is_extreme hd ha hb hc he ht U V hne hB hD bad).angle.not_ge h
end FourCycle
end
#print axioms FourCycle.failure_is_extreme
#print axioms FourCycle.directional72_angle
#print axioms FourCycle.directional72_up_to_sixteen

/- ===== WireGap.lean ===== -/

noncomputable section
namespace FourCycle
open Finset Real
variable {d r : ℕ} {S : Sites} {J : Mask} {t : ℝ}

lemma dot_add (p q z : PlaneVec) : pairDot (p+q) z = pairDot p z + pairDot q z := by
  simp only [pairDot,Prod.fst_add,Prod.snd_add];ring

lemma dot_sum (p : Fin 4 → PlaneVec) (z : PlaneVec) :
    ∑ i, pairDot (p i) z = pairDot (∑ i, p i) z := by
  simp only [Fin.sum_univ_succ,dot_add,Finset.sum_empty,Finset.univ_eq_empty,
    add_zero]

lemma vertex_cost (p q w : PlaneVec) (hp : unitDir p) (hq : unitDir q) (l : Bool) :
    length2D (p - if l then w else -w) + length2D (q - if l then w else -w) ≤
    2 + length2D w^2 - 2*pairDot (if l then p+q else 0) w + pairDot (p+q) w := by
  cases l
  · have h1 := one_leg p (-w) hp
    have h2 := one_leg q (-w) hq
    simp only [Bool.false_eq_true,if_false,Prod.fst_add,Prod.snd_add,len_minus,pairDot,Prod.fst_zero,
      Prod.snd_zero,Prod.fst_neg,Prod.snd_neg] at h1 h2 ⊢
    linarith
  · simp only [if_true,dot_add]
    linarith only [one_leg p w hp,one_leg q w hq]

/-- A single calculation covers every vertex bipartition. -/
lemma eight_legs (hs : unitSites S) (hb : balanced S) (K : Mask) (w : PlaneVec) :
    (∑ i, (length2D ((S i).1 - if K i then w else -w) +
            length2D ((S i).2 - if K i then w else -w))) ≤
      8 + 4*length2D w^2 - 2*pairDot (flux S K) w := by
  apply (sum_le_sum (s:=univ) (fun i _ => vertex_cost (S i).1 (S i).2 w
    (hs i).1 (hs i).2 (K i))).trans
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,dot_sum,dot_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold balanced at hb
  rw [hb]
  have h0 : pairDot 0 w = 0 := by simp [pairDot]
  rw [h0]
  unfold flux
  push_cast
  apply le_of_eq;ring

/-- A pair of opposite hubs with separation t/2 realizes the quadratic discount.
This is a coordinate proof of the equal-weight form of Lemma 2.1. -/
theorem wire_discount (hd : 2 ≤ d) (hr : 0 < r) (hs : unitSites S) (hb : balanced S)
    (ht : 0 < t) (hg : hasGap d r (length2D (flux S J)) t) :
    ∃ w : PlaneVec, length2D w = t/4 ∧
      wireCost d r S J w (-w) ≤ (8-t^2/4)*Real.log d := by
  have hd1 : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hl := Real.log_pos hd1
  have hg' := hg hr
  have hp : 0 < length2D (flux S J) := by
    linarith only [ht,hg',div_nonneg (Real.log_nonneg hr1) hl.le]
  obtain ⟨z,hz,hz'⟩ := normalize_hub _ hp
  let w := (t/4) • z
  have hw : length2D w = t/4 := len_scale hz (by positivity)
  have hw' : pairDot (flux S J) w = (t/4)*length2D (flux S J) := by
    rw [← hz'];unfold w
    simp only [pairDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  have hw2 : length2D (w - -w) = t/2 := by
    rw [sub_neg_eq_add,← two_smul ℝ w]
    unfold w
    rw [smul_smul,len_scale hz (by positivity)];ring
  refine ⟨w,hw,?_⟩
  have hall := eight_legs hs hb J w
  rw [hw,hw'] at hall
  have hlog : Real.log r ≤ (length2D (flux S J)-t)*Real.log d := by
    apply (div_le_iff₀ hl).mp
    linarith only [hg']
  unfold wireCost
  rw [hw2]
  linarith only [mul_le_mul_of_nonneg_right hall hl.le,
    mul_le_mul_of_nonneg_left hlog ht.le]
end FourCycle
end
#print axioms FourCycle.wire_discount

/- ===== Price.lean ===== -/

noncomputable section
namespace FourCycle
open Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {a b c e : PlaneVec} {t : ℝ}

/-- Two necessary properties of an ordinary spectral price. Natural logarithms.
Only values on nonzero tensors matter. The width has been bounded by four.
No rank or overlap hypothesis occurs in either property. -/
structure PriceRules (S : Sites) (H : Tensor F d → ℝ) : Prop where
  combine : ∀ X Y, X ≠ 0 → Y ≠ 0 → X+Y ≠ 0 →
    H (X+Y) ≤ max (H X) (H Y) + 4*Real.log 2
  route : ∀ (X : Tensor F d) (J : Mask) (r : ℕ) (x y : PlaneVec),
    X ≠ 0 → 0 < r → routed J r X → H X ≤ wireCost d r S J x y

/-- Remaining external comparison, weakened to the two necessary price rules.
It is a proposition, not a declaration of a proof. The universal price ceiling
is imposed on ONE arbitrary tensor. No split, rank or gap is specified.
Compare Zhu--Ren--Liu, equation (7.2), with total width bounded by four. -/
def SharedLabelComparison (F : Type) [RCLike F] : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a b c e : PlaneVec,
    unitDir a → unitDir b → unitDir c → unitDir e →
    ∀ X : Tensor F d, 0 < ‖⟪cycle F d,X⟫_F‖ → ∀ K : ℝ,
    (∀ H : Tensor F d → ℝ, PriceRules (siteList a b c e) H → H X ≤ K) →
    8*Real.log d ≤ K + 4*Real.log ((‖cycle F d‖*‖X‖)^2 / ‖⟪cycle F d,X⟫_F‖^2)

/-- Geometric discount for a nonzero routed tensor, in every allowed price. -/
lemma price_drop {S : Sites} {J : Mask} {r : ℕ} {X : Tensor F d} {H : Tensor F d → ℝ}
    (hd : 2 ≤ d) (hs : unitSites S) (hb : balanced S) (ht : 0 < t)
    (hx : X ≠ 0) (hX : routed J r X) (hg : hasGap d r (length2D (flux S J)) t)
    (price : PriceRules S H) : H X ≤ (8-t^2/4)*Real.log d := by
  have hr := wire_positive hX hx
  obtain ⟨w,_,hw⟩ := wire_discount hd hr hs hb ht hg
  exact (price.route X J r w (-w) hx hr hX).trans hw

/-- Simultaneous savings for the two different flattenings. No assumption
about the existence of a price controlling overlap is used. -/
theorem two_price_bound (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (H : Tensor F d → ℝ) (price : PriceRules (siteList a b c e) H) :
    H (U+V) ≤ (8-t^2/4)*Real.log d + 4*Real.log 2 := by
  obtain ⟨bal,fb,fd⟩ := cycle_sites a b c e
  have units := cycle_units ha hb hc he
  rw [← fb] at hB
  rw [← fd] at hD
  have ub := fun (h : U ≠ 0) => price_drop hd units bal ht h (wireB U) hB price
  have uv := fun (h : V ≠ 0) => price_drop hd units bal ht h (wireD V) hD price
  have pos : 0 ≤ 4*Real.log 2 := mul_nonneg (by norm_num)
    (Real.log_nonneg (by norm_num))
  by_cases h : U = 0
  · rw [h,zero_add] at hne ⊢
    exact (uv hne).trans (le_add_of_nonneg_right pos)
  by_cases g : V = 0
  · rw [g,add_zero]
    exact (ub h).trans (le_add_of_nonneg_right pos)
  exact (price.combine U V h g hne).trans
    (add_le_add (max_le (ub h) (uv g)) (le_refl _))

lemma invert_price {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 8*Real.log x ≤ (8-t^2/4)*Real.log x +
      4*Real.log 2 + 4*Real.log (z^2/y^2)) :
    y^2 ≤ 2/x^(t^2/16)*z^2 := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num)
    (by positivity),Real.log_rpow hx]
  rw [Real.log_div (by positivity) (by positivity)] at h
  linarith only [h]

/-- Directional72 follows from the shared-label comparison. -/
theorem directional72_of_comparison (cmp : SharedLabelComparison F) : Directional72 F := by
  intro d hd a b c e ha hb hc he t ht U V hne hB hD
  by_cases h : 0 < ‖⟪cycle F d,U+V⟫_F‖
  · have hp := norm_pos_iff.2 (cycle_ne_zero F (show 0 < d by omega))
    exact invert_price (by exact_mod_cast (show 0 < d by omega)) h
      (mul_pos hp (norm_pos_iff.2 hne))
      (cmp d hd a b c e ha hb hc he _ h _ (two_price_bound hd ha hb hc he ht U V hne hB hD))
  · rw [le_antisymm (le_of_not_gt h) (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)]
    positivity
end FourCycle
end

#print axioms FourCycle.two_price_bound
#print axioms FourCycle.directional72_of_comparison

/- ===== Twirl.lean ===== -/
noncomputable section
namespace FourCycle
open Real Finset
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ}

def legVec (i : Side d) : Fin 4 → Fin d := ![i.1.1,i.1.2,i.2.1,i.2.2]
lemma leg_inj : Function.Injective (legVec (d:=d)) := by
  intro i j h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1))
    (Prod.ext (congrFun h 2) (congrFun h 3))

abbrev Flags (d : ℕ) := Fin 4 → Fin d → Bool
abbrev Spins (d : ℕ) := Side d × Flags d
def phase (F : Type) [RCLike F] (s : Flags d) (i j : Side d) : F :=
  ∏ k, signAt F (s k) (legVec i k) * signAt F (s k) (legVec j k)

lemma phase_sum (i j : Side d) :
    ∑ s : Flags d, phase F s i j = if j=i then (Fintype.card (Flags d):F) else 0 := by
  by_cases h : j=i
  · subst j; simp [phase]
  rw [if_neg h]
  have h' : ¬ ∀ k, legVec i k = legVec j k := fun e => h (leg_inj (funext e)).symm
  obtain ⟨k,hk⟩ := not_forall.mp h'
  unfold phase
  rw [← Fintype.prod_sum (fun (l : Fin 4) (s : Fin d → Bool) =>
    signAt F s (legVec i l) * signAt F s (legVec j l))]
  exact prod_eq_zero (mem_univ k) (by simpa only [mul_one] using cancel_sign _ _ hk (1:F))

lemma phase_norm (s : Flags d) (i j : Side d) : ‖phase F s i j‖ = 1 := by
  simp [phase,norm_prod,norm_mul]

variable [NeZero d]

def spinPerm (u : Side d) : Equiv.Perm (Index d) :=
  ((rearrange d).trans ((Equiv.addRight u).prodCongr
    (Equiv.addRight (rotate d u)))).trans (rearrange d)

/-- Common cyclic shifts on the two copies of each label and independent
signs, with a matched sign on each leg of a shared label. -/
def spin (s : Spins d) : Op F d := twist (spinPerm s.1)
  (fun p => phase F s.2 (rotate d (rearrange d p).1) (rearrange d p).2)

theorem spin_iso (s : Spins d) (X : Tensor F d) : ‖spin s X‖ = ‖X‖ :=
  twist_iso _ _ (fun _ => phase_norm _ _ _) X

lemma spin_at (s : Spins d) (X : Tensor F d) (i j : Side d) :
    spin s X (rearrange d (i,j)) = phase F s.2 (rotate d i) j *
    flatD X (i+s.1) (j+rotate d s.1) := rfl

theorem spin_sum (X : Tensor F d) :
    ∑ s : Spins d, spin s X =
      ((Fintype.card (Flags d) : F)*⟪cycle F d,X⟫_F) • cycle F d := by
  ext p
  obtain ⟨⟨i,j⟩,rfl⟩ := (rearrange d).surjective p
  have ht : cycle F d (rearrange d (i,j)) = if j = rotate d i then 1 else 0 := by
    exact diagonal_entry _ _ _ _ _ _ _ _
  rw [lp_sum,PiLp.smul_apply,ht,smul_eq_mul,
    Fintype.sum_prod_type (fun s : Spins d => spin s X (rearrange d (i,j)))]
  simp only [spin_at,← sum_mul,phase_sum]
  by_cases hj : j = rotate d i
  · subst j
    simp only [if_true,mul_one,← mul_sum,diagonal_inner]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  · simp [hj]

/-- Scale the orbit so its mean is the exact target. -/
def rescale (X : Tensor F d) : F :=
  (Fintype.card (Side d) : F) / ⟪cycle F d,X⟫_F

def orbit (X : Tensor F d) (s : Spins d) : Tensor F d :=
  rescale X • spin s X

theorem orbit_sum (X : Tensor F d) (hp : 0 < ‖⟪cycle F d,X⟫_F‖) :
    ∑ s, orbit X s = (Fintype.card (Spins d):F) • cycle F d := by
  unfold orbit
  rw [← smul_sum,spin_sum,smul_smul]
  congr 1
  have he := norm_pos_iff.mp hp
  unfold rescale Spins
  rw [Fintype.card_prod (α:=Side d) (β:=Flags d),Nat.cast_mul]
  field_simp

def ratioSq (X : Tensor F d) : ℝ := (‖cycle F d‖*‖X‖)^2 / ‖⟪cycle F d,X⟫_F‖^2

theorem orbit_norm (X : Tensor F d) (s : Spins d) :
    ‖orbit X s‖^2 = ratioSq X * ‖cycle F d‖^2 := by
  have hc : (Fintype.card (Side d):ℝ) = ‖cycle F d‖^2 := by
    rw [target_norm_sq]; simp only [Side,Vertex,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul]; ring
  unfold orbit rescale ratioSq
  rw [norm_smul,spin_iso,norm_div,RCLike.norm_natCast,hc]
  ring
end FourCycle
end
#print axioms FourCycle.orbit_sum
#print axioms FourCycle.orbit_norm

/- ===== Powers.lean ===== -/
noncomputable section
namespace FourCycle
open Finset Real
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d n : ℕ}

abbrev Copies (F : Type) [RCLike F] (d n : ℕ) :=
  EuclideanSpace F (Fin n → Index d)
def word (X : Fin n → Tensor F d) : Copies F d n :=
  WithLp.toLp 2 (fun p => ∏ i, X i (p i))
def repeated (T : Tensor F d) (n : ℕ) := word (fun _ : Fin n => T)

lemma word_sq (X : Fin n → Tensor F d) :
    ‖word X‖^2 = ∏ i, ‖X i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ p : Fin n → Index d, ‖∏ i, X i (p i)‖^2) = _
  simp only [norm_prod,← prod_pow,EuclideanSpace.norm_sq_eq]
  exact (Fintype.prod_sum (fun (i : Fin n) (p : Index d) => ‖X i p‖^2)).symm

lemma repeated_sq (T : Tensor F d) (n : ℕ) :
    ‖repeated T n‖^2 = (‖T‖^2)^n := by
  rw [repeated,word_sq,prod_const,card_univ,Fintype.card_fin]

variable [NeZero d]

def sampleWord (X : Tensor F d) (s : Fin n → Spins d) : Copies F d n :=
  word (fun i => orbit X (s i))

theorem sample_norm (X : Tensor F d) (s : Fin n → Spins d) :
    ‖sampleWord X s‖^2 = (ratioSq X)^n * ‖repeated (cycle F d) n‖^2 := by
  rw [sampleWord,word_sq,repeated_sq]
  simp only [orbit_norm, prod_const,card_univ,Fintype.card_fin,mul_pow]

theorem sample_sum (X : Tensor F d) (hp : 0 < ‖⟪cycle F d,X⟫_F‖) (n : ℕ) :
    ∑ s : Fin n → Spins d, sampleWord X s =
    (Fintype.card (Fin n → Spins d):ℝ) • repeated (cycle F d) n := by
  ext p
  rw [lp_sum,PiLp.smul_apply,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_natCast,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  change (∑ s : Fin n → Spins d, ∏ i, orbit X (s i) (p i)) =
    (Fintype.card (Spins d):F)^n * ∏ i, cycle F d (p i)
  rw [← Fintype.prod_sum (fun (i : Fin n) (s : Spins d) => orbit X s (p i))]
  simp only [← lp_sum,orbit_sum X hp,PiLp.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]

end FourCycle
end
#print axioms FourCycle.sample_norm
#print axioms FourCycle.sample_sum

/- ===== Amplify.lean ===== -/
noncomputable section
namespace FourCycle
open Finset Real
open scoped InnerProductSpace
variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Select a sum before any cost function is given. The selected sum works
simultaneously for all subadditive costs bounded on the individual atoms. -/
lemma select_sum (g : I → E) (T : E) (B : ℝ)
    (hm : ∑ i, g i = (Fintype.card I:ℝ) • T) (hb : ∀ i, ‖g i-T‖^2 ≤ B)
    (N : ℕ) :
    ∃ Z : E, ‖Z - (N:ℝ) • T‖^2 ≤ (N:ℝ)*B ∧
      ∀ (p : E → ℝ) (L : ℝ), p 0 ≤ 0 → (∀ X Y, p (X+Y) ≤ p X + p Y) →
      (∀ i, p (g i) ≤ L) → p Z ≤ (N:ℝ)*L := by
  induction N with
  | zero => exact ⟨0,by simp,fun p L h _ _ => by simpa using h⟩
  | succ n ih =>
    obtain ⟨Z,hz,hc⟩ := ih
    have hn : ∑ i, ⟪Z-(n:ℝ) • T,g i-T⟫_ℝ ≤ ∑ _ : I, (0:ℝ) := by
      rw [← inner_sum,sum_sub_distrib,hm,sum_const,card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ,sub_self,inner_zero_right,sum_const_zero]
    obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hn
    refine ⟨Z+g i,?_,?_⟩
    · rw [Nat.cast_succ,add_smul,one_smul,add_sub_add_comm,norm_add_sq_real]
      linarith only [hz,hi,hb i]
    · intro p L h ha hg
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (ha _ _).trans (add_le_add (hc p L h ha hg) (hg i))

variable {F : Type} [RCLike F] {d : ℕ} [NeZero d] {n : ℕ}
omit [NeZero d] in
lemma ratio_one (X : Tensor F d) (hp : 0 < ‖⟪cycle F d,X⟫_F‖) : 1 ≤ ratioSq X := by
  rw [ratioSq,le_div_iff₀ (by positivity),one_mul]
  exact pow_le_pow_left₀ hp.le (norm_inner_le_norm _ _) 2

lemma sample_error (X : Tensor F d) (hp : 0 < ‖⟪cycle F d,X⟫_F‖)
    (s : Fin n → Spins d) :
    ‖sampleWord X s - repeated (cycle F d) n‖^2 ≤
      4 * ratioSq X ^ n * ‖repeated (cycle F d) n‖^2 := by
  have h : ‖repeated (cycle F d) n‖ ≤ ‖sampleWord X s‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sample_norm]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (ratio_one X hp))
  have h1 := (norm_sub_le (sampleWord X s) (repeated (cycle F d) n)).trans
    (add_le_add le_rfl h)
  rw [← two_mul] at h1
  apply (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
  rw [mul_pow,sample_norm];exact le_of_eq (by ring)

/-- Amplify a positive overlap into a fixed relative error of 1/8 using
N samples. The output is chosen independently of the price function. -/
theorem amplify (X : Tensor F d) (hp : 0 < ‖⟪cycle F d,X⟫_F‖) (n N : ℕ)
    (hN : 256*(ratioSq X)^n ≤ (N:ℝ)) :
    ∃ Z : Copies F d n, ‖Z - repeated (cycle F d) n‖ ≤ ‖repeated (cycle F d) n‖/8 ∧
      ∀ (p : Copies F d n → ℝ) (L : ℝ), p 0 ≤ 0 → (∀ A B, p (A+B) ≤ p A + p B) →
      (∀ (s : Fin n → Spins d) (r : ℝ), p (r • sampleWord X s) ≤ L) →
      p Z ≤ (N:ℝ)*L := by
  have hx : 0 < ratioSq X := lt_of_lt_of_le zero_lt_one (ratio_one X hp)
  have hn : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  let T := repeated (cycle F d) n
  obtain ⟨Y,hy,hpY⟩ := select_sum (sampleWord X) T _ (sample_sum X hp n)
    (sample_error X hp) N
  refine ⟨(N:ℝ)⁻¹ • Y,?_,?_⟩
  · change ‖(N:ℝ)⁻¹ • Y-T‖ ≤ ‖T‖/8
    rw [show (N:ℝ)⁻¹ • Y - T = (N:ℝ)⁻¹ • (Y - (N:ℝ) • T) by
      rw [smul_sub,inv_smul_smul₀ hn.ne'],norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hn]
    apply le_of_sq_le_sq _ (by positivity)
    apply hy.trans
    change (N:ℝ)*(4*ratioSq X^n*‖T‖^2) ≤ ((N:ℝ)*(‖T‖/8))^2
    linarith only [mul_le_mul_of_nonneg_right hN
      (by positivity : 0 ≤ (N:ℝ)*‖T‖^2)]
  · intro p L h ha hg
    exact hpY (fun A => p ((N:ℝ)⁻¹ • A)) L (by simpa using h)
      (fun A B => by dsimp only;rw [smul_add];exact ha _ _) (fun s => hg s _)
end FourCycle
end
#print axioms FourCycle.amplify

/- ===== Accuracy.lean ===== -/

noncomputable section
namespace FourCycle
open Real Finset Filter Topology
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d n : ℕ}

/-- A normalized exponential price on n copies, derived in the paper from
a single spectral system. The tensor-power upper bound also allows a scalar. -/
structure CopyRules [NeZero d] (S : Sites) (H : Tensor F d → ℝ)
    (P : Copies F d n → ℝ) : Prop extends PriceRules S H where
  localAction : ∀ (X : Tensor F d) (s : Spins d) (c : F), X ≠ 0 → c ≠ 0 →
    H (c • spin s X) ≤ H X
  zero : P 0 ≤ 0
  add : ∀ A B, P (A+B) ≤ P A + P B
  product : ∀ (W : Fin n → Tensor F d) (r : ℝ),
    P (r • word W) ≤ ∏ i, Real.exp ((H (W i)-8*Real.log d)/4)

/-- The outstanding fixed-accuracy input. A specialized consequence of
Arithmetic tensor geometry, Theorem 8.1 (G = 0), and the flat existence result.
The constant may depend on the alphabet and the sites but must be uniform
in the number of copies. There is no cosine, exponent gap or rank in the test. -/
def FixedAccuracy (F : Type) [RCLike F] : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a b c e : PlaneVec,
    unitDir a → unitDir b → unitDir c → unitDir e →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ Z : Copies F d n,
      ‖Z-repeated (cycle F d) n‖ ≤ ‖repeated (cycle F d) n‖/8 →
      ∃ (H : Tensor F d → ℝ) (P : Copies F d n → ℝ),
        (∀ [NeZero d], CopyRules (siteList a b c e) H P) ∧ C ≤ P Z

lemma cheap_power {R q C : ℝ} (hr : 1 ≤ R) (hq : 0 < q) (hc : 0 < C) (h : R*q < 1) :
    ∃ n N : ℕ, 1 ≤ n ∧ 256*R^n ≤ (N:ℝ) ∧ (N:ℝ)*q^n < C := by
  have r : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ R*q by positivity) h
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (show 0 < C/257 by positivity)))).exists
  refine ⟨n,⌈256*R^n⌉₊,hn,Nat.le_ceil _,?_⟩
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 256*R^n)
  have h1 : (⌈256*R^n⌉₊:ℝ) ≤ 257*R^n := by linarith [(show 1 ≤ R^n from one_le_pow₀ hr)]
  change (R*q)^n < C/257 at hn'
  rw [mul_pow,lt_div_iff₀ (by norm_num)] at hn'
  linarith only [hn',mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ q^n)]

lemma orbit_price [NeZero d] {S : Sites} {H : Tensor F d → ℝ} {P : Copies F d n → ℝ}
    (laws : CopyRules S H P) (X : Tensor F d) (hp : 0 < ‖⟪cycle F d,X⟫_F‖)
    (s : Fin n → Spins d) (r : ℝ) :
    P (r • sampleWord X s) ≤ (Real.exp ((H X-8*Real.log d)/4))^n := by
  have hx : X ≠ 0 := by intro h; simp [h] at hp
  have hn : rescale X ≠ 0 := div_ne_zero
    (by exact_mod_cast (Fintype.card_pos (α:=Side d)).ne') (norm_pos_iff.mp hp)
  apply (laws.product (fun i => orbit X (s i)) r).trans
  apply le_trans (b:=∏ _ : Fin n, Real.exp ((H X-8*Real.log d)/4)) _ (by simp)
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro i _
  apply Real.exp_le_exp.mpr
  have h : H (orbit X (s i)) ≤ H X := laws.localAction X (s i) _ hx hn
  linarith only [h]

theorem comparison_of_fixed (fixed : FixedAccuracy F) : SharedLabelComparison F := by
  intro d hd a b c e ha hb hc he X hp K ceiling
  haveI : NeZero d := ⟨by omega⟩
  have hR := ratio_one X hp
  have hpos : 0 < ratioSq X := lt_of_lt_of_le zero_lt_one hR
  change 8*Real.log d ≤ K+4*Real.log (ratioSq X)
  by_contra! bad
  let q := Real.exp ((K-8*Real.log d)/4)
  have hq : 0 < q := Real.exp_pos _
  have hcheap : ratioSq X * q < 1 := by
    rw [← Real.log_lt_log_iff (by positivity : 0 < ratioSq X*q)
      (by norm_num : (0:ℝ)<1), Real.log_mul hpos.ne' hq.ne', Real.log_one]
    unfold q
    rw [Real.log_exp]
    linarith
  obtain ⟨C,hC,lower⟩ := fixed d hd a b c e ha hb hc he
  obtain ⟨n,N,hn,hN,hsmall⟩ := cheap_power hR hq hC hcheap
  obtain ⟨Z,hz,all⟩ := amplify X hp n N hN
  obtain ⟨H,P,laws,hpZ⟩ := lower n hn Z hz
  have law : CopyRules (siteList a b c e) H P := laws
  have htop := ceiling H law.toPriceRules
  have major : Real.exp ((H X-8*Real.log d)/4) ≤ q :=
    Real.exp_le_exp.mpr (by linarith only [htop])
  have hlast := all P (q^n) law.zero law.add (fun s r =>
    (orbit_price law X hp s r).trans (pow_le_pow_left₀ (Real.exp_pos _).le major n))
  exact hsmall.not_ge (hpZ.trans hlast)

theorem directional72_of_fixed (fixed : FixedAccuracy F) : Directional72 F :=
  directional72_of_comparison (comparison_of_fixed fixed)
end FourCycle
end
#print axioms FourCycle.comparison_of_fixed
#print axioms FourCycle.directional72_of_fixed

/- ===== Disk.lean ===== -/

noncomputable section
namespace FourCycle
open Real Filter Topology
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {a b c e : PlaneVec} {t : ℝ}

def rate (d r : ℕ) : ℝ := Real.log r / Real.log d

def disk (x y s : ℝ) : ℝ := (x+s)^2+(max 0 (y+s-2))^2

def toll (X : Tensor F d) : ℝ := √(16*Real.log (2*ratioSq X)/Real.log d)

lemma rate_pos (hd : 2 ≤ d) {r : ℕ} (hr : 0 < r) : 0 ≤ rate d r :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ r from hr)))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))

lemma toll_nonneg (X : Tensor F d) : 0 ≤ toll X := Real.sqrt_nonneg _

lemma target_iff_power (hd : 2 ≤ d) (U V : Tensor F d)
    (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) :
    target72 t U V ↔ (d:ℝ)^(t^2/16) ≤ 2*ratioSq (U+V) := by
  have h : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold target72 ratioSq
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_comm (‖⟪_,_⟫_F‖^2)]

lemma target_iff_toll (hd : 2 ≤ d) (ht : 0 < t) (U V : Tensor F d)
    (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) : target72 t U V ↔ t ≤ toll (U+V) := by
  have hn : (1:ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have h : (0:ℝ) < d := by linarith
  have h1 := ratio_one (U+V) hp
  have h2 : 1 ≤ 2*ratioSq (U+V) := by linarith
  have hp' : 0 < 2*ratioSq (U+V) := by linarith
  have h3 := Real.log_nonneg h2
  have h4 := Real.log_pos hn
  rw [target_iff_power hd U V hp, ← Real.log_le_log_iff (by positivity) hp',
    Real.log_rpow h,toll,Real.le_sqrt ht.le (by positivity),le_div_iff₀ h4]
  constructor <;> intro hh <;> linarith only [hh]

lemma disk_of_placement (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hB : hasGap d r (length2D (b-e)) t)
    (hD : hasGap d m (length2D (a+b+c+e)) t) :
    disk (rate d r) (rate d m) t ≤ 4 := by
  have par : length2D (b-e)^2+length2D (b+e)^2=4 := by
    rw [len_sq,len_sq]
    simp only [pairDot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
    unfold unitDir at hb he
    linarith only [hb,he]
  have hg : length2D (a+b+c+e) ≤ 2+length2D (b+e) := by
    rw [show a+b+c+e = (a+c)+(b+e) by abel]
    linarith only [len_triangle (a+c) (b+e),len_triangle a c,unit_len ha,unit_len hc]
  have hr0 := rate_pos hd hr
  have ub : rate d r+t ≤ length2D (b-e) := by unfold rate;linarith only [hB hr]
  have ud : max 0 (rate d m+t-2) ≤ length2D (b+e) := by
    apply max_le (len_pos _)
    unfold rate
    linarith only [hD hm,hg]
  exact (add_le_add (pow_le_pow_left₀ (by positivity) ub 2)
    (pow_le_pow_left₀ (le_max_left _ _) ud 2)).trans par.le

lemma disk_strict {x y u v : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : u < v) :
    disk x y u < disk x y v := by
  have h₁ : (x+u)^2 < (x+v)^2 := by nlinarith
  have h₂ : max 0 (y+u-2) ≤ max 0 (y+v-2) := max_le_max le_rfl (by linarith)
  exact add_lt_add_of_lt_of_le h₁ (pow_le_pow_left₀ (le_max_left _ _) h₂ 2)

lemma inside_placement {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hin : disk x y s < 4) :
    ∃ t : ℝ, s < t ∧ ∃ a b c e : PlaneVec,
      unitDir a ∧ unitDir b ∧ unitDir c ∧ unitDir e ∧
      x+t ≤ length2D (b-e) ∧ y+t ≤ length2D (a+b+c+e) := by
  have hcts : Continuous (disk x y) := by unfold disk; fun_prop
  have hlt : ∀ᶠ t in 𝓝[>] s, disk x y t < 4 :=
    (hcts.continuousAt.eventually_lt continuousAt_const hin).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t,hst,ht⟩ := (hgt.and hlt).exists
  unfold disk at ht
  have h0 : 0 < 4-(x+t)^2 := by linarith only [ht,sq_nonneg (max 0 (y+t-2))]
  have h1 : max 0 (y+t-2) ≤ √(4-(x+t)^2) := by
    rw [Real.le_sqrt (le_max_left _ _) h0.le]
    linarith only [ht]
  obtain ⟨a,b,c,e,ha,hb,hc,he,hu,hv⟩ :=
    terminal_placement (by linarith : 0 < x+t) (Real.sqrt_pos.2 h0)
      (by rw [Real.sq_sqrt h0.le];ring)
  refine ⟨t,hst,a,b,c,e,ha,hb,hc,he,hu.ge,?_⟩
  linarith only [hv,(le_max_right 0 (y+t-2)).trans h1]
end FourCycle
end

/- ===== Core72.lean ===== -/

noncomputable section
namespace FourCycle
open Real Filter Topology
open scoped InnerProductSpace
variable {F : Type} [RCLike F] {d : ℕ} {a b c e : PlaneVec} {t : ℝ}

/-- The residual inequality contains no terminal vectors or free gap t. -/
def CircleCore (F : Type) [RCLike F] : Prop :=
  ∀ d : ℕ, 16 < d → ∀ U V : Tensor F d, U ≠ 0 → V ≠ 0 → U+V ≠ 0 →
    0 < ‖⟪cycle F d,U+V⟫_F‖ →
    ⟪U,V⟫_ℝ < -(127/128:ℝ)*‖U‖*‖V‖ →
    (2*ratioSq (U+V))^7*‖U+V‖^2 < ‖U‖^2+‖V‖^2 →
    4 ≤ disk (rate d (flatB U).rank) (rate d (flatD V).rank) (toll (U+V))

lemma sharp_loss (hd : 2 ≤ d) (ht : 0 < t) (U V : Tensor F d)
    (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) (bad : ¬target72 t U V)
    (hx : Extreme t U V) :
    (2*ratioSq (U+V))^7*‖U+V‖^2 < ‖U‖^2+‖V‖^2 := by
  have h1 : 2*ratioSq (U+V) < (d:ℝ)^(t^2/16) :=
    lt_of_not_ge (fun h => bad ((target_iff_power hd U V hp).mpr h))
  have hn : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h2 := ratio_one (U+V) hp
  have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ 2*ratioSq (U+V)) h1.le 7
  rw [← Real.rpow_mul_natCast (by linarith : (0:ℝ) ≤ d)] at h3
  have h4 : t^2/16*(↑(7:ℕ):ℝ) ≤ t-t^2/16 := by push_cast; nlinarith [hx.t_le]
  exact (mul_le_mul_of_nonneg_right
    (h3.trans (Real.rpow_le_rpow_of_exponent_le hn h4)) (sq_nonneg _)).trans_lt hx.energy

/-- Any counterexample to the four-direction statement violates the
angle-free disk inequality, with the strong energy constraint. -/
theorem directional72_of_core (core : CircleCore F) : Directional72 F := by
  intro d hd a b c e ha hb hc he t ht U V hne hB hD
  change target72 t U V
  by_contra bad
  have hp : 0 < ‖⟪cycle F d,U+V⟫_F‖ := by
    by_contra! h
    apply bad
    unfold target72
    rw [le_antisymm h (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hx := failure_is_extreme hd ha hb hc he ht U V hne hB hD bad
  have h1 := wire_positive (wireB U) hx.left_ne
  have h2 := wire_positive (wireD V) hx.right_ne
  have h3 := disk_of_placement hd ha hb hc he ht h1 h2 hB hD
  have h4 : toll (U+V) < t := lt_of_not_ge
    (fun h => bad ((target_iff_toll hd ht U V hp).mpr h))
  have h5 := core d hx.dim U V hx.left_ne hx.right_ne hne hp hx.angle
    (sharp_loss hd ht U V hp bad hx)
  exact h5.not_gt ((disk_strict (rate_pos hd h1) (toll_nonneg _) h4).trans_le h3)

theorem disk_of_directional72 (h : Directional72 F) (hd : 2 ≤ d) (U V : Tensor F d)
    (hU : U ≠ 0) (hne : U+V ≠ 0) (hp : 0 < ‖⟪cycle F d,U+V⟫_F‖) :
    4 ≤ disk (rate d (flatB U).rank) (rate d (flatD V).rank) (toll (U+V)) := by
  by_contra! hin
  obtain ⟨t,ht,a,b,c,e,ha,hb,hc,he,ub,ud⟩ :=
    inside_placement (rate_pos hd (wire_positive (wireB U) hU)) (toll_nonneg _) hin
  have ht0 := lt_of_le_of_lt (toll_nonneg _) ht
  have hB : hasGap d (flatB U).rank (length2D (b-e)) t := by
    intro _; unfold rate at ub;linarith only [ub]
  have hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t := by
    intro _; unfold rate at ud;linarith only [ud]
  exact ht.not_ge ((target_iff_toll hd ht0 U V hp).mp
    (h d hd a b c e ha hb hc he t ht0 U V hne hB hD))

theorem directional72_iff_core : Directional72 F ↔ CircleCore F := by
  constructor
  · intro h d hd U V hU _ hne hp _ _
    exact disk_of_directional72 h (by omega) U V hU hne hp
  · exact directional72_of_core

/-- One branch of the original question, unconditional at arbitrary dimension.
The maximum tensor angle is measured in the underlying real inner product. -/
theorem directional72_ratio (hd : 2 ≤ d)
    (ha : unitDir a) (hb : unitDir b) (hc : unitDir c) (he : unitDir e)
    (ht : 0 < t) (U V : Tensor F d) (hne : U+V ≠ 0)
    (hB : hasGap d (flatB U).rank (length2D (b-e)) t)
    (hD : hasGap d (flatD V).rank (length2D (a+b+c+e)) t)
    (h : ‖U‖^2+‖V‖^2 ≤ (2*ratioSq (U+V))^7 * ‖U+V‖^2) :
    target72 t U V := by
  by_cases hp : 0 < ‖⟪cycle F d,U+V⟫_F‖
  · by_contra bad
    exact (sharp_loss hd ht U V hp bad
      (failure_is_extreme hd ha hb hc he ht U V hne hB hD bad)).not_ge h
  · unfold target72
    rw [le_antisymm (le_of_not_gt hp) (norm_nonneg _),zero_pow (by decide : 2 ≠ 0)]
    positivity

end FourCycle
end
#print axioms FourCycle.directional72_iff_core
#print axioms FourCycle.directional72_ratio

/- ===== Audit72.lean ===== -/

namespace FourCycle
open Filter
variable {F : Type} [RCLike F]

/-- The sequence result with the fixed-accuracy theorem as the only
non-elementary external hypothesis. -/
theorem cancellation_from_fixed (fixed : FixedAccuracy F)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (A B D : ∀ d : ℕ, Tensor F d)
    (caps : ∀ t : ℝ, 0 < t → ∀ᶠ d : ℕ in atTop,
      ((flatA (A d)).rank:ℝ) ≤ (d:ℝ)^(1+t) ∧
      ((flatB (B d)).rank:ℝ) ≤ (d:ℝ)^(1+t) ∧
      ((flatD (D d)).rank:ℝ) ≤ (d:ℝ)^(18/5+t))
    (success : ∀ᶠ d : ℕ in atTop,
      ‖cycle F d - (A d+B d+D d)‖ ≤ ε * ‖cycle F d‖) :
    ∀ β : ℝ, β < alpha → ∀ᶠ d : ℕ in atTop,
      (d:ℝ)^β < min ‖A d‖ ‖B d‖ / ‖cycle F d‖ :=
  necessary_exponent (directional72_of_fixed fixed) hε hε' A B D caps success

theorem finite_from_fixed (fixed : FixedAccuracy F) {d : ℕ} (hd : d = 2^100000)
    (A B D : Tensor F d)
    (ha : (flatA A).rank ≤ d) (hb : (flatB B).rank ≤ d)
    (hc : ((flatD D).rank:ℝ) ≤ (d:ℝ)^((18:ℝ)/5))
    (he : ‖cycle F d - (A+B+D)‖ ≤ (1:ℝ)/2 * ‖cycle F d‖) :
    (2:ℝ)^5300 < min ‖A‖ ‖B‖ / ‖cycle F d‖ :=
  finite_5300 (directional72_of_fixed fixed) hd A B D ha hb hc he

end FourCycle

-- Read the premises before the kernel-axiom summary.
#print FourCycle.Directional72
#print FourCycle.CircleCore
#print FourCycle.FixedAccuracy
#check FourCycle.directional72_iff_core
#check FourCycle.directional72_of_fixed
#check FourCycle.cancellation_from_fixed
#check FourCycle.finite_from_fixed
#print axioms FourCycle.cancellation_from_fixed
#print axioms FourCycle.finite_from_fixed
