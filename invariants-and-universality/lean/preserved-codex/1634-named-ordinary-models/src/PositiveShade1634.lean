import PlantColumn1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

def HasImage (M A i x z : ZFSet.{u}) := ∃ u ∈ M, Img M u x z ∧ pair i u ∈ A

def CanShade (P : Plain M a b c) (J A K q d e r z : ZFSet.{u}) (l : Prop) :=
  ∀ i x y, Paint A i x K → Paint r i y z → CrossSign P J i x y K z (Front M i q d e r) l

def CanLink (M b c U A K p r z : ZFSet.{u}) :=
  ∀ i ∈ c, ∃ w ∈ M, FrontData M i p w ∧
    ∀ x ∈ b, ∀ y ∈ b, HasImage M A i x K → HasImage M r i y z →
      (x ∈ y → InRow M U i x y z w) ∧ (y ∈ x → InRow M U i y x K w)

include B in
theorem has_image_iff (bm : b ∈ M) (l : x ∈ b) (k : z ∈ b) :
    HasImage M A i x z ↔ Paint A i x z := by
  refine ⟨?_,fun m => ⟨_,B.transitive (atoms_in B.space bm (B.transitive B.nat omega_zero))
    (image_mem l k),is_img B bm l k,m⟩⟩
  rintro ⟨_,_,a,r⟩
  rw [a.eq] at r
  exact r

include B v s in
theorem can_link_iff (h : GView C q d e r) (m : Support M c b a A)
    (l : K ∈ b) (k : z ∈ d) :
    CanLink M b c (EarlyRow P J X true) A K (GData q d e r) r z ↔
      CanShade P J A K q d e r z True := by
  have bm := v.second.1
  have cm := v.third.1
  have zb := h.graph.1 k
  constructor
  · intro w i x y a u
    obtain ⟨ic,xb,_⟩ := Paint.typed m a
    obtain ⟨_,yb,_⟩ := Paint.typed h.entries u
    have f := h.front B v ic
    obtain ⟨_,_,t,n⟩ := w _ ic
    obtain rfl := (h.front_data B (B.transitive cm ic)).mp t
    obtain ⟨v,b⟩ := n x xb y yb ((has_image_iff B bm xb l).mpr a)
      ((has_image_iff B bm yb zb).mpr u)
    exact ⟨fun r => ⟨fun _ => (row_iff B bm cm ic xb yb zb (f.raw s.raw)).mp (v r),
      fun t => (t trivial).elim⟩, fun r => ⟨fun _ => (row_iff B bm cm ic yb xb l (f.raw s.raw)).mp (b r),
      fun t => (t trivial).elim⟩⟩
  intro g i ic
  have im := B.transitive cm ic
  have j := (h.front B v ic).raw s.raw
  refine ⟨_,B.transitive s.raw.mem j,(h.front_data B im).mpr rfl,?_⟩
  intro x xb y yb a u
  have m := g i x y ((has_image_iff B bm xb l).mp a) ((has_image_iff B bm yb zb).mp u)
  exact ⟨fun w => (row_iff B bm cm ic xb yb zb j).mpr ((m.1 w).1 trivial),
    fun w => (row_iff B bm cm ic yb xb l j).mpr ((m.2 w).1 trivial)⟩


set_option maxHeartbeats 4200000 in
include B v s in
theorem shade_internal (h : GView C q d e r) (m : Support M c b a A)
    (l : K ∈ b) (ym : Y ∈ M) (dm : D ∈ M) :
    ZFSet.sep (fun z => z ∈ Y ∨ (z ∉ D ∧
      CanLink M b c (EarlyRow P J X true) A K (GData q d e r) r z)) d ∈ M := by
  have y := B.space
  have u := early_in B v.second.1 v.third.1 s.book.mem s.raw true
  have a := (((((two ym dm).cons u).cons v.second.1).cons v.third.1).cons
    (B.transitive v.second.1 l)).cons (B.transitive B.nat omega_zero)
  have b := ((a.cons m.1).cons (C.graph.down C.graph.carrier_mem h.valid)).cons h.entries.1
  apply coded y h.dom b
  unfold CanLink FrontData Cut HasImage Img InRow
  space_def y b
  all_goals exact input.up.up.up.up.up.up

end IU1634.Internal
