import IUFixedStreams

/-!
# Finite tests on internal rectangles

Each binary predicate below is represented by its actual set of pairs.
Finite conjunctions and disjunctions use arbitrary finite external index
types. They require only the finitely many sets that represent the tests.
-/
set_option autoImplicit false
noncomputable section
namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open StreamOps
open scoped Classical

abbrev Z := ZFSet.{0}

def Inside (E X Y : Z) (R : Z → Z → Prop) : Prop := pairSep R X Y ∈ E

namespace Inside
variable {E X Y : Z} {R S : Z → Z → Prop} (B : BoundedOps E) (hx : X ∈ E) (hy : Y ∈ E)

theorem congr (h : Inside E X Y R) (eq : ∀ x ∈ X, ∀ y ∈ Y, R x y ↔ S x y) :
    Inside E X Y S := by
  have e : pairSep R X Y = pairSep S X Y := by
    apply ZFSet.ext
    intro z
    rw [mem_pairSep,mem_pairSep]
    exact exists_congr fun x => and_congr_right fun hx =>
      exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => eq x hx y hy
  unfold Inside
  rwa [← e]

include B hx hy

theorem intersect (hr : Inside E X Y R) (hs : Inside E X Y S) :
    Inside E X Y (fun x y => R x y ∧ S x y) := by
  have h := rel B hx hy [pairSep R X Y,pairSep S X Y]
    (by unfold Inside at hr hs; simp [hr,hs])
    (both (member (pack (arg 1) (arg 0)) (arg 5)) (member (pack (arg 1) (arg 0)) (arg 6)) 0)
    (by decide) (fun x y => pair x y ∈ pairSep R X Y ∧ pair x y ∈ pairSep S X Y)
    (fun _ _ _ => Iff.rfl)
  exact Inside.congr h fun _ h1 _ h2 => and_congr (mem_rel h1 h2) (mem_rel h1 h2)

theorem complement (hr : Inside E X Y R) : Inside E X Y (fun x y => ¬ R x y) := by
  have h := rel B hx hy [pairSep R X Y] (by unfold Inside at hr; simp [hr])
    (negation (member (pack (arg 1) (arg 0)) (arg 5)) 0) (by decide)
    (fun x y => pair x y ∉ pairSep R X Y) (fun _ _ _ => Iff.rfl)
  exact Inside.congr h fun _ h1 _ h2 => not_congr (mem_rel h1 h2)

theorem constant (p : Prop) : Inside E X Y (fun _ _ => p) := by
  have top := rel B hx hy [] (by simp) (equal (arg 0) (arg 0) 0) (by decide)
    (fun _ y => y = y) (fun _ _ _ => Iff.rfl)
  by_cases h : p
  · exact Inside.congr top fun _ _ _ _ => by simp [h]
  · exact Inside.congr (complement B hx hy top) fun _ _ _ _ => by simp [h]

theorem finite_all {I : Type} [Finite I] {f : I → Z → Z → Prop}
    (h : ∀ i, Inside E X Y (f i)) : Inside E X Y (fun x y => ∀ i, f i x y) := by
  let _ := Fintype.ofFinite I
  have sub (s : Finset I) : Inside E X Y (fun x y => ∀ i ∈ s, f i x y) := by
    induction s using Finset.induction_on with
    | empty => exact Inside.congr (constant B hx hy True) fun _ _ _ _ => by simp
    | @insert i s _ ih =>
      exact Inside.congr (intersect B hx hy (h i) ih) fun _ _ _ _ => by simp
  exact Inside.congr (sub Finset.univ) fun _ _ _ _ => by simp

theorem finite_ex {I : Type} [Finite I] {f : I → Z → Z → Prop}
    (h : ∀ i, Inside E X Y (f i)) : Inside E X Y (fun x y => ∃ i, f i x y) := by
  have k := finite_all B hx hy (fun i => complement B hx hy (h i))
  exact Inside.congr (complement B hx hy k) fun _ _ _ _ => by simp

theorem bit (b : Bool) (hr : Inside E X Y R) :
    Inside E X Y (fun x y => b = true ↔ R x y) := by
  cases b
  · exact Inside.congr (complement B hx hy hr) fun _ _ _ _ => by simp
  · exact Inside.congr hr fun _ _ _ _ => by simp

theorem boolean {I : Type} [Fintype I] (F : (I → Bool) → Bool)
    {f : I → Z → Z → Prop} (h : ∀ i, Inside E X Y (f i)) :
    Inside E X Y (fun x y => F (fun i => decide (f i x y)) = true) := by
  have k := finite_ex B hx hy fun p : I → Bool =>
    intersect B hx hy (constant B hx hy (F p = true))
      (finite_all B hx hy (fun i => bit B hx hy (p i) (h i)))
  apply Inside.congr k
  intro x _ y _
  constructor
  · rintro ⟨p,hp,he⟩
    have eq : p = fun i => decide (f i x y) :=
      funext fun i => Bool.eq_iff_iff.mpr ((he i).trans decide_eq_true_iff.symm)
    rwa [← eq]
  · exact fun h => ⟨_,h,fun _ => decide_eq_true_iff⟩

end Inside
end IU1081
