import IU1077CompareRails
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {B : ℕ} (hh : W.FourPoint δ) (l : 50000*(B+1) ≤ m)
  {E : Type} [Group E] (f : G →* E) (he : f.ker = normalClosure ({t} : Set G))

include A hh he l
/-- No new conjugacies between short elements whose images survive,
when the conjugator is lifted with least length. -/
theorem conjugator {x y z : G} (bx : W.d 1 x ≤ B) (by' : W.d 1 y ≤ B)
    {u : E} (mem : u⁻¹*f z ∈ zpowers (f 1))
    (least : ∀ v : G, u⁻¹*f v ∈ zpowers (f 1) → W.d 1 z ≤ W.d 1 v)
    (e : f y * f z = f z * f x) (nx : f x ≠ 1) : y*z = z*x := by
  by_contra ne
  let S := A.turns hh (A.ready l)
  let r := y*z*(z*x)⁻¹
  have nr : r ≠ 1 := mt mul_inv_eq_one.mp ne
  have kr : r ∈ normalClosure ({t} : Set G) := by
    rw [← he,MonoidHom.mem_ker]
    unfold r
    rw [map_mul,map_inv,map_mul,map_mul,e,mul_inv_cancel]
  obtain ⟨a,s,hs,big,small⟩ := A.kernel_cut hh l kr nr
  have ks := wheel_killed f he hs
  have d : W.d (r*z) (y*z) ≤ B := by
    rw [show y*z = r*z*x by unfold r; group,W.length_translate]
    exact bx
  have d' := (W.d_symm _ _).le.trans d
  have big' : 100*(B+20*A.D+1) < A.lens a 1 r := by
    unfold threshold at big
    have := A.margin
    omega
  obtain ⟨p,q⟩ := S.both_long (a := a) (s := s) (v := r*z) (b := y) (u := y*z)
    (r := r) (B := B) hs (show A.lens a s r ≤ 24*(20*A.D) by omega)
    ((A.lens_bound hh _ _ _).trans (Nat.add_le_add by' (by change 12*A.D ≤ 20*A.D; omega)))
    ((A.lens_bound hh _ _ _).trans (Nat.add_le_add d' (by change 12*A.D ≤ 20*A.D; omega)))
    (A.optimal hh (W.best_side f mem least y s ks) hs)
    (A.optimal hh (W.best_side' f mem least r s ks) hs) big'
  have g : B+60*A.D < A.lens (y⁻¹*a) 1 z := by
    rw [A.view]
    change B+3*(20*A.D) < A.lens a y (y*z) at p
    omega
  have k : B+60*A.D < A.lens (r⁻¹*a) 1 z := by
    rw [A.view]
    change B+3*(20*A.D) < A.lens a r (r*z) at q
    omega
  have ok := A.same_period hh g k (A.near_view d') (A.near_view d)
  have h : (z⁻¹*(y⁻¹*a))⁻¹*x*(z⁻¹*(y⁻¹*a)) ∈ zpowers t := by
    change (y⁻¹*a)⁻¹*(r⁻¹*a) ∈ zpowers t at ok
    convert ok using 1
    unfold r
    group
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp h
  have zt : f t = 1 := MonoidHom.mem_ker.mp (by rw [he]; exact subset_normalClosure rfl)
  have b := congrArg f hi
  rw [map_zpow,zt,one_zpow,map_mul,map_mul,map_inv] at b
  apply nx
  apply (MulAut.conj (f (z⁻¹*(y⁻¹*a)))⁻¹).injective
  rw [map_one,MulAut.conj_apply,inv_inv,← b]

end
end IU1077.Spin.Marking
