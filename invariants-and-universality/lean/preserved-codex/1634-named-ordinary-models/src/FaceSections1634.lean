import FourCover1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c F H x y z w : ZFSet.{u}}

include B in
theorem anchor_small (v : StepBound M omega a) (h : Charts M a b F) (k : Charts M b c H)
    (u : x ∈ c) (y z) : Smallest M c (Anchor M F H x y z) := by
  by_cases p : ∃ i j, Loc M H x y i ∧ Loc M H x z j
  · obtain ⟨i,j,l,r⟩ := p
    have d := wedge_small B v h (k.range l) (k.range r)
    obtain ⟨A,m,s,b,g⟩ := k.preimage B u d
    refine ⟨A,m,s,b,?_⟩
    rintro t e ⟨i',_,j',_,n,_,a,b,q,f⟩
    rw [k.unique a l,k.unique b r] at f
    exact g t e ⟨n,q,f⟩
  have e := B.transitive B.nat omega_zero
  refine ⟨∅,e,fun _ t => (notMem_empty _ t).elim,B.below_sub e B.nat
    (fun _ t => (notMem_empty _ t).elim),?_⟩
  rintro t u ⟨i,_,j,_,_,_,a,b,_⟩
  exact (p ⟨i,j,a,b⟩).elim

include B in
theorem roof_small (v : StepBound M omega a) (h : Charts M a b F) (k : Charts M b c H)
    (u : x ∈ c) (r : y ∈ c) (s : z ∈ c) : Smallest M c (Roof M F H x y z) :=
  union_smallest B (anchor_small B v h k u y z)
    (union_smallest B (anchor_small B v h k r x z) (anchor_small B v h k s x y))

def RowAt (M F H u w : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ t ∈ M, t = pair y z ∧ u = pair x t ∧ Roof M F H x y z w

theorem row_exact {M F H x y z w : ZFSet.{u}} (xm : x ∈ M) (ym : y ∈ M)
    (zm : z ∈ M) (p : pair y z ∈ M) :
    RowAt M F H (tuple x y z) w ↔ Roof M F H x y z w := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,e,d⟩
    obtain ⟨rfl,f⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    exact d
  exact fun h => ⟨_,xm,_,ym,_,zm,_,p,rfl,rfl,h⟩

structure FaceCover (M c L : ZFSet.{u}) : Prop where
  mem : L ∈ M
  count : NumberedRows M (triples c) c L
  covers : ∀ x ∈ c, ∀ y ∈ c, ∀ z ∈ c, ∀ w ∈ c,
    pair (tuple y z w) x ∈ L ∨ pair (tuple x z w) y ∈ L ∨
    pair (tuple x y w) z ∈ L ∨ pair (tuple x y z) w ∈ L

include B in
theorem roof_relation (hc : c ∈ M) (hf : F ∈ M) (hh : H ∈ M) :
    relation (triples c) c (RowAt M F H) ∈ M := by
  apply B.rel (B.space.prod hc (B.space.prod hc hc)) hc
  unfold RowAt Roof Anchor Wedge Leg Loc Within
  internal_def


include B in
theorem face_cover {t} (v : Levels M l a b c t) : ∃ L, FaceCover M c L := by
  have h := v.steps B
  obtain ⟨F,f⟩ := h.2.1.charts B
  obtain ⟨H,k⟩ := h.2.2.charts B
  have m := v.third.1
  let L := relation (triples c) c (RowAt M F H)
  have eq {x y z w} (i : x ∈ c) (j : y ∈ c) (l : z ∈ c) (r : w ∈ c) :
      pair (tuple x y z) w ∈ L ↔ Roof M F H x y z w := by
    have a := B.transitive m i
    have b := B.transitive m j
    have d := B.transitive m l
    have u : tuple x y z ∈ triples c := pair_mem_prod.mpr ⟨i,pair_mem_prod.mpr ⟨j,l⟩⟩
    unfold L
    rw [rel_mem,row_exact a b d (B.space.pairing b d)]
    simp only [u,r,true_and]
  refine ⟨L,roof_relation B m f.mem k.mem,?_,?_⟩
  · intro i hi
    obtain ⟨x,u,p,t,rfl⟩ := mem_prod.mp hi
    obtain ⟨y,j,z,l,rfl⟩ := mem_prod.mp t
    obtain ⟨D,dm,s,b,a⟩ := roof_small B h.1 f k u j l
    exact ⟨D,dm,s,b,fun w r z => a w r ((eq u j l r).mp z)⟩
  intro x i y j z l w r
  rw [eq j l r i,eq i l r j,eq i j r l,eq i j l r]
  exact roof_cover B f k h.1.next.2.1.1 i j l r

end IU1634.Internal
