import IU1772StoppedProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! The two-variable update map and both halves of the cut bijection
are functions in the ground. All input graphs are unnumbered. -/

def Replaces (M D U i v q : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ x ∈ M, v = pair p x ∧ pair i x ∈ q ∧
    ∀ j ∈ D, j ≠ i → ∀ y ∈ U, pair j y ∈ q ↔ pair j y ∈ p

section
variable {B : Type (u+1)} {c : Env M B} {d a l f g : B → ZFSet.{u}} (W : Space M)
include W

def replaceTest (hd : Slot c d) (hu : Slot c a) (hi : Slot c l) (hv : Slot c f) (hq : Slot c g) :
    Test c (fun w => Replaces M (d w) (a w) (l w) (f w) (g w)) :=
  ((Test.pairIs W Slot.new.up Slot.new hv.up.up).and
    ((Test.edge W hi.up.up Slot.new hq.up.up).and
      (Test.every W hd.up.up ((Test.eq Slot.new hi.up.up.up).not.imp
        (Test.every W hu.up.up.up ((Test.edge W Slot.new.up Slot.new hq.up.up.up.up).iff
          (Test.edge W Slot.new.up Slot.new Slot.new.up.up.up))))))).ex.ex
end

theorem graph_ext {f g : ZFSet.{u}} (hf : f ⊆ prod D U) (hg : g ⊆ prod D U)
    (h : ∀ j ∈ D, ∀ y ∈ U, pair j y ∈ f ↔ pair j y ∈ g) : f = g := by
  apply ZFSet.ext
  intro z
  constructor
  · intro k
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp (hf k)
    exact (h j hj y hy).mp k
  · intro k
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp (hg k)
    exact (h j hj y hy).mpr k

namespace Bank
variable (b : Bank M D U A R)
include b

theorem update_iff (hi : i ∈ D) (p : b.forcing.Conditions) (x : (b.site hi).Conditions)
    (q : b.forcing.Conditions) :
    Replaces M D U i (pair p.val x.val) q.val ↔ q.val = (b.update hi p x).val := by
  have hq := graph_iff.mp q.property
  constructor
  · rintro ⟨a,_,c,_,eq,k,m⟩
    obtain ⟨e,f⟩ := pair_inj.mp eq
    subst a c
    apply graph_ext hq.2.1.1 (graph_iff.mp (b.update hi p x).property).2.1.1
    intro j hj y hy
    by_cases ne : j = i
    · subst j
      exact Iff.trans ⟨fun w => (hq.2.1.2 i hi).unique w k,fun w => w.symm ▸ k⟩ put_here.symm
    · exact (m j hj ne y hy).trans (put_away hj ne hy).symm
  · intro e
    rw [e]
    exact ⟨_,(graph_iff.mp p.property).1,_,b.space.down (b.site hi).carrier_mem x.property,rfl,
      put_here.mpr rfl,fun _ hj ne _ hy => put_away hj ne hy⟩

theorem update_code (hi : i ∈ D) :
    let C := b.forcing.carrier
    let X := (b.site hi).carrier
    let F := pairSep (Replaces M D U i) (prod C X) C
    F ∈ M ∧ IsFunc (prod C X) C F ∧
      ∀ p : b.forcing.Conditions, ∀ x : (b.site hi).Conditions, ∀ y,
        pair (pair p.val x.val) y ∈ F ↔ y = put D U i x.val p.val := by
  intro C X F
  have v := (two b.dom b.res).cons (b.space.down b.dom hi)
  have g (p : b.forcing.Conditions) (x : (b.site hi).Conditions) (y : ZFSet.{u}) :
      pair (pair p.val x.val) y ∈ F ↔ y = put D U i x.val p.val := by
    refine rel_pair.trans ⟨fun k => (b.update_iff hi p x ⟨_,k.2.1⟩).mp k.2.2,?_⟩
    rintro rfl
    exact ⟨pair_mem_prod.mpr ⟨p.property,x.property⟩,(b.update hi p x).property,
      (b.update_iff hi p x (b.update hi p x)).mpr rfl⟩
  refine ⟨relation b.space (b.space.prod b.graphs_mem (b.site hi).carrier_mem) b.graphs_mem v _
    (replaceTest b.space (parameter v 1).up.up (parameter v 2).up.up (parameter v 0).up.up
      Slot.new.up Slot.new),⟨rel_sub,?_⟩,g⟩
  intro z hz
  obtain ⟨p,hp,x,hx,rfl⟩ := mem_prod.mp hz
  have k := g ⟨p,hp⟩ ⟨x,hx⟩
  exact ⟨_,(k _).mpr rfl,fun y h => (k y).mp h⟩

theorem factor_functions (hh : H ∈ M) (hs : H ⊆ D) :
    let C := b.forcing.carrier
    let X := (b.left hh hs).carrier
    let Y := (b.right hh).carrier
    IsFunc C (prod X Y) (pairSep (Join M) C (prod X Y)) ∧
    IsFunc (prod X Y) C (pairSep (fun t p => Join M p t) (prod X Y) C) := by
  obtain ⟨_,_,g⟩ := b.factor_codes hh hs
  intro C X Y
  refine ⟨⟨rel_sub,?_⟩,⟨rel_sub,?_⟩⟩
  · intro p hp
    have l := (b.project hh hs ⟨p,hp⟩).property
    have r := (graph_iff.mp hp).part_mem b.space b.res (diff_mem b.space b.dom hh)
      (fun _ h => (mem_sdiff.mp h).1)
    refine ⟨_,(g p hp _ l _ (graph_iff.mpr r)).1.mpr ⟨rfl,rfl⟩,?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (rel_pair.mp hz).2.1
    obtain ⟨u,v⟩ := (g p hp x hx y hy).1.mp hz
    exact congrArg₂ pair u v
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    have m := graph_iff.mpr (glue b.space hs (graph_iff.mp hx) (graph_iff.mp hy))
    exact ⟨_,(g _ m x hx y hy).2.mpr rfl,fun _ h =>
      (g _ (rel_pair.mp h).2.1 x hx y hy).2.mp h⟩

end Bank

end MixedBV.Ground.Relative.Native
end
