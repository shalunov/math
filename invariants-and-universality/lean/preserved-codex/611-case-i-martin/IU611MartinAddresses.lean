import IU611MartinAlternative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Ordinal addresses are absolute for the canonical inclusion. -/

section
variable {N : Sets.{u}} [zn : ZF N] (l : Inclusion N M)
variable {X Y A B I J K R S T : N.obj}

theorem peakUp (h : Peak N X A I J) :
    Peak M (l.up X) (l.up A) (l.up I) (l.up J) :=
  ⟨(congrArg l.up h.1).trans l.ordered,l.ordinal h.2.1,l.ordinal h.2.2.1,
    l.sub.mpr h.2.2.2.1,l.sub.mpr h.2.2.2.2.1,h.2.2.2.2.2.imp (congrArg _) (congrArg _)⟩

theorem boxUp (o : N.Ordinal A) (h : Box N A B) :
    Box M (l.up A) (l.up B) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := (l.members ..).mp hx
    obtain ⟨_,_,_,k,u⟩ := (h _).mp hi
    exact ⟨_,_,_,peakUp l k,l.mem.mpr u⟩
  rintro ⟨m,i,j,k,u⟩
  have sub (v) (p : M.sub v m) (ov : M.Ordinal v) : M.mem v (l.up A) := by
    rcases ordinalSub ov.1 k.ord p with e|e
    · exact e.symm ▸ u
    exact (l.ordinal o).1 _ u _ e
  have vi := sub _ k.2.2.2.1 k.2.1
  have vj := sub _ k.2.2.2.2.1 k.2.2.1
  obtain ⟨I,hi,rfl⟩ := (l.members ..).mp vi
  obtain ⟨J,hj,rfl⟩ := (l.members ..).mp vj
  obtain ⟨H,hh,rfl⟩ := (l.members ..).mp u
  rw [k.1,← l.ordered,l.mem]
  exact (h _).mpr ⟨_,_,_,⟨rfl,memberOrd o hi,memberOrd o hj,
    l.sub.mp k.2.2.2.1,l.sub.mp k.2.2.2.2.1,
    k.2.2.2.2.2.imp l.injective l.injective⟩,hh⟩

theorem priorIff (h : Box N A B) (hx : N.mem X B) (hy : N.mem Y B) :
    Prior M (l.up X) (l.up Y) ↔ Prior N X Y := by
  obtain ⟨_,_,_,k,_⟩ := (h _).mp hx
  obtain ⟨_,_,_,p,_⟩ := (h _).mp hy
  rw [(peakUp l k).rel (peakUp l p),k.rel p]
  have eq (x y) : l.up x = l.up y ↔ x = y := ⟨l.injective,congrArg _⟩
  simp only [Lt3,l.mem,eq]

theorem numberingUp (h : Box N A B) (k : Numbering N B R) :
    Numbering M (l.up B) (l.up R) := by
  refine ⟨l.graphUp k.1,fun x hx y => ?_⟩
  obtain ⟨X,m,rfl⟩ := (l.members ..).mp hx
  rw [l.evaluate k.1 m,l.members]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨_,hi,p,rfl⟩ := (k.2 _ m _).mp hv
    exact ⟨_,l.mem.mpr hi,(priorIff l h hi m).mpr p,(l.evaluate k.1 hi).symm⟩
  rintro ⟨i,hi,p,rfl⟩
  obtain ⟨I,v,rfl⟩ := (l.members ..).mp hi
  exact ⟨_,(k.2 _ m _).mpr ⟨_,v,(priorIff l h v m).mp p,rfl⟩,(l.evaluate k.1 v).symm⟩

theorem encodeUp (h : Encode N I J T) : Encode M (l.up I) (l.up J) (l.up T) := by
  obtain ⟨_,rfl,_,_,_,o,b,k,v,e⟩ := h
  exact ⟨_,l.ordered,_,_,_,l.ordinal o,boxUp l o b,numberingUp l b k,l.mem.mpr v,l.edge.mpr e⟩

end

theorem digitsOrd (e : Encode M i j t) : M.Ordinal i ∧ M.Ordinal j := by
  obtain ⟨_,rfl,_,_,_,_,b,_,v,_⟩ := e
  obtain ⟨_,_,_,p,_⟩ := (b _).mp v
  obtain ⟨rfl,rfl⟩ := orderedEq.mp p.1
  exact ⟨p.2.1,p.2.2.1⟩

theorem encodeDown (ht : M.isTrans t) (x y w : (model ht).obj)
    (e : Encode M ((inc ht).up x) ((inc ht).up y) ((inc ht).up w)) :
    Encode (model ht) x y w := by
  haveI : ZF (model ht) := modelZF ht
  obtain ⟨o,p⟩ := digitsOrd e
  obtain ⟨_,_,k⟩ := encodeExists ((innerOrdinalIff ht x).mp o) ((innerOrdinalIff ht y).mp p)
  obtain rfl := (inc ht).injective (e.unique (encodeUp _ k))
  exact k

end IU611.Martin
