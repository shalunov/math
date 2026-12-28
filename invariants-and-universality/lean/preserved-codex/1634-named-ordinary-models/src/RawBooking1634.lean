import BookSlots1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H i J A D K F : ZFSet.{u}} {P : Plain M a b c}

def Listed (M J i A D : ZFSet.{u}) := ∃ t ∈ M, t = pair A D ∧ SlotFor M J t i

structure Book (P : Plain M a b c) (J : ZFSet.{u}) : Prop where
  mem : J ∈ M
  unique : ∀ {i A D U V}, Listed M J i A D → Listed M J i U V → A = U ∧ D = V
  later : ∀ {O H} (C : Comparison P O H) {σ U V}, SignedBank C.graph (prod b b) b σ U V →
    ∀ X, AtMost M b X → ∃ i ∈ c, Listed M J i U V ∧ i ∉ X

include B in
theorem book_exists (v : Levels M l a b c t) (P : Plain M a b c) : ∃ J, Book P J := by
  obtain ⟨x,y,z⟩ := v.steps B
  have d := z.square B
  obtain ⟨X,m,k⟩ := graph_size B x y
  have u := (d.self B).times B ((atoms_size B (y.square B)).up B z) d
  obtain ⟨Y,n,h,e⟩ := z.countable B u.1 u.2
  have w := (locked_size B v P.q).times B ((m.up B z).times B ⟨n,h⟩ d) d
  have s := (z.smaller B).times B (z.smaller B) d
  have t := s.times B w d
  obtain ⟨W,wm,wk,wa⟩ := z.small_sets B t.1 t.2 z.base.mem (B.idBound z.base.mem)
  have ww := AtMost.times B (X := W) (Y := W) ⟨wm,wk⟩ ⟨wm,wk⟩ d
  obtain ⟨J,jm,f⟩ := d.mul B ww.1 d.mem ww.2 (B.idBound d.mem)
  refine ⟨J,jm,?_,?_⟩
  · rintro i A D U V ⟨_,_,rfl,p⟩ ⟨_,_,rfl,q⟩
    exact pair_inj.mp (slot_unique f p q)
  intro O H C σ U V g Z z'
  have bank {D} (r : AtMost M b D) (l : D ⊆ prod (prod b b) C.graph.carrier) : D ∈ W := by
    refine wa _ r.1 ?_ r.2
    intro p a
    obtain ⟨_,j,_,o,rfl⟩ := mem_prod.mp (l a)
    obtain ⟨_,j',g,hg,r,⟨rm,sub,sm⟩,rfl,_⟩ := (C.stage.cond _).mp o
    exact pair_mem_prod.mpr ⟨j,pair_mem_prod.mpr ⟨j',pair_mem_prod.mpr
      ⟨k g hg,(e _).mpr ⟨rm,sub,x.reduce B rm sm⟩⟩⟩⟩
  have b' := pair_mem_prod.mpr ⟨bank g.yes g.yesSub,bank g.no g.noSub⟩
  obtain ⟨i,j,q,l⟩ := slot_escape B z f jm ww.1 b' z'
  exact ⟨i,j,⟨_,B.space.pairing g.yes.1 g.no.1,rfl,q⟩,l⟩

def rightSet (M Y D : ZFSet.{u}) := ZFSet.sep (fun x => ∃ i ∈ M, pair i x ∈ D) Y

include B in
theorem AtMost.right {X Y} (v : Square M K) (xm : X ∈ M) (ym : Y ∈ M)
    (h : AtMost M K D) (s : D ⊆ prod X Y) :
    AtMost M K (rightSet M Y D) ∧ ∀ i z, pair i z ∈ D → z ∈ rightSet M Y D := by
  let R := relation D Y (fun p z => ∃ i ∈ M, p = pair i z)
  have dm := h.1
  have rm : R ∈ M := B.rel dm ym (by internal_def)
  have tm : rightSet M Y D ∈ M := B.sep ym (by internal_def)
  refine ⟨⟨tm,B.image_bound v dm tm rm h.2 ?_ ?_⟩,?_⟩
  · intro p x y a b
    obtain ⟨_,_,_,_,rfl⟩ := rel_mem.mp a
    exact (pair_inj.mp (rel_mem.mp b).2.2.choose_spec.2).2
  · intro x a
    obtain ⟨z,_,im,u⟩ := mem_sep.mp a
    exact ⟨_,u,rel_mem.mpr ⟨u,z,_,im,rfl⟩⟩
  intro i z u
  obtain ⟨i',z'⟩ := pair_mem_prod.mp (s u)
  exact mem_sep.mpr ⟨z',_,B.transitive xm i',u⟩

end IU1634.Internal
