import IU611MartinSelectors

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

/- The selected functions are a real image. Collection bounds the
actual ordinal codes uniformly. Quotient in the full product with
that bound, and collapse only its represented classes. -/

variable {u : M.obj}

theorem Selected.family (h : Selected M c r u d a) : Family M d a := by
  intro f hf
  obtain ⟨_,_,_,_,_,s⟩ := (h _).mp hf
  exact s.rep

theorem familyBound (h : Family M d a) :
    ∃ k p, ProductOf M d k p ∧ M.sub a p := by
  let P := fun f i => ∀ x y, M.atPair f x y → M.mem y i
  have dp : DefRel M P := by apply D.binary;unfold P;repeat' foStep
  have bound (f) (hf : M.mem f a) : ∃ i, M.Ordinal i ∧ P f i := by
    have rep := h _ hf
    obtain ⟨b,hb⟩ := rangeExists rep.1
    have ob : Ordinals M b := by
      intro y hy
      obtain ⟨_,hx,e⟩ := (hb _).mp hy
      rw [(val rep.1 e).2]
      exact rep.2 _ hx
    have t := unionOrd ob
    refine ⟨_,succOrdinal t,fun x y e => ?_⟩
    have l := (hb y).mpr ⟨_,(val rep.1 e).1,e⟩
    have sub : M.sub y (M.sUnion b) := fun _ k => (z.union_spec ..).mpr ⟨_,l,k⟩
    exact succMem.mpr (Or.symm (ordinalSub (ob _ l).1 t sub))
  obtain ⟨k,o,q⟩ := collect a dp bound
  obtain ⟨p,hp⟩ := productOf d o
  refine ⟨_,_,hp,fun f hf => (hp.2 f).mpr ?_⟩
  obtain ⟨_,sub,_,v⟩ := q _ hf
  have g := (h _ hf).1
  exact ⟨g.1,fun i hi => ⟨sub _ (v _ _ (g.2 _ hi)),g.2 _ hi⟩⟩

theorem ClassIndex.index (k : ClassIndex M p a t g) : Index M a t g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l⟩ := k
  exact l

theorem chosenIndex (ad : AD M) (dc : DCR M) (hc : Cantor M c) (hd : Degrees M d)
    (r u : M.obj) :
    ∃ a k p t g, Selected M c r u d a ∧ RealImage M c a ∧
      ProductOf M d k p ∧ M.sub a p ∧ ClassIndex M p a t g ∧
      RealImage M c t ∧ ∀ θ, IsTheta M c θ → M.mem t θ := by
  obtain ⟨a,h,sm⟩ := selectedExists hc r u d
  obtain ⟨k,p,w,sub⟩ := familyBound h.family
  obtain ⟨t,g,hg⟩ := representedQuotient ad dc hc hd w.family sub sm
  have l := hg.index
  have st := sm.forward l.2.1 l.2.2.1
  exact ⟨_,_,_,_,_,h,sm,w,sub,hg,st,fun _ θ => st.belowTheta l.1 θ⟩

def Included (M : Sets.{u}) [ZF M] (c r u f x d : M.obj) :=
  ∃ i a, M.atPair f d i ∧ Test M c r u d i a ∧ M.mem x a

def Recognized (M : Sets.{u}) [ZF M] (c r u f x : M.obj) :=
  Large M (Included M c r u f x)

theorem includedD {c r u f x d : α → M.obj} (hc : E.V c) (hr : E.V r)
    (hu : E.V u) (hf : E.V f) (hx : E.V x) (hd : E.V d) :
    D E (fun w => Included M (c w) (r w) (u w) (f w) (x w) (d w)) := by
  unfold Included
  repeat' first | apply testD | foStep

theorem recognizedD {c r u f x : α → M.obj} (hc : E.V c) (hr : E.V r)
    (hu : E.V u) (hf : E.V f) (hx : E.V x) :
    D E (fun w => Recognized M (c w) (r w) (u w) (f w) (x w)) := by
  simp only [Recognized,largeIff,BaseAt,Baire]
  repeat' first | apply includedD | coneStep

theorem changeRep (hf : Rep M d f) (e : Same M f g)
    (h : Recognized M c r u f x) : Recognized M c r u g x := by
  apply (Large.meet h e).mp
  rintro _ ⟨⟨_,a,k,l,hx⟩,_,m,n⟩
  obtain rfl := (val hf.1 k).2.trans (val hf.1 m).2.symm
  exact ⟨_,a,n,l,hx⟩

theorem invariant (hc : Cantor M c) (hx : M.mem x c) (hy : M.mem y c)
    (e : M.atPair r x y) (u f : M.obj) :
    Recognized M c r u f x ↔ Recognized M c r u f y := by
  have presentBoth := (present hc hx u).meet (present hc hy u)
  constructor
  · intro h
    apply (Large.meet h presentBoth).mp
    rintro t ⟨⟨_,_,k,g,w⟩,l,v⟩
    obtain ⟨_,s⟩ := tcExists (M.pair u (IU823FO.degree t))
    exact ⟨_,_,k,g,(g.agree s hx hy (l _ s) (v _ s) e).mp w⟩
  intro h
  apply (Large.meet h presentBoth).mp
  rintro t ⟨⟨_,_,k,g,w⟩,l,v⟩
  obtain ⟨_,s⟩ := tcExists (M.pair u (IU823FO.degree t))
  exact ⟨_,_,k,g,(g.agree s hx hy (l _ s) (v _ s) e).mpr w⟩

end IU611.Martin
