import IU611Collapse

/-! Every countable transitive set has a presentation on a subset of
the model's ω. Conversely each node of such a presentation is HC. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {r : M.obj}

def Presentation (M : Sets.{u}) (d r f : M.obj) :=
  M.sub d M.omega ∧ Square M r d ∧ Fold M d r f ∧ M.InjOn f d

theorem inverseOn (hf : M.Map f b c) (inj : M.InjOn f b) :
    ∃ d g, M.sub d c ∧ M.Map g d b ∧ M.InjOn g d ∧ M.Onto g d b := by
  obtain ⟨d,hd⟩ := rangeExists (graph hf)
  have sub : M.sub d c := by
    intro x hx
    obtain ⟨_,hi,he⟩ := (hd _).mp hx
    rw [(val (graph hf) he).2]
    exact (hf.2 _ hi).1
  let R := fun x y => M.atPair f y x
  have tot (x) (hx : M.mem x d) : ∃ y, M.mem y b ∧ R x y := (hd _).mp hx
  have un (x) (_ : M.mem x d) (i j) (hi : M.mem i b) (hj : M.mem j b)
      (e : R x i) (k : R x j) : i = j :=
    inj _ _ hi hj ((val (graph hf) e).2.symm.trans (val (graph hf) k).2)
  obtain ⟨g,hg,k⟩ := makeGraph (P:=R) (by apply D.binary;unfold R;fo) tot un
  have eq (x) (hx : M.mem x d) := (val (graph hf) (k _ hx)).2
  refine ⟨d,g,sub,hg,fun x y hx hy e => ?_,fun y hy => ?_⟩
  · exact (eq _ hx).trans ((congrArg (M.app f) e).trans (eq _ hy).symm)
  have hx := (hd _).mpr ⟨_,hy,(hf.2 _ hy).2⟩
  exact ⟨_,hx,inj _ _ (hg.2 _ hx).1 hy (eq _ hx).symm⟩

theorem present (ht : M.isTrans t) (h : M.AtMost t M.omega) :
    ∃ d r g, Presentation M d r g ∧ M.Map g d t ∧ M.Onto g d t := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨d,g,sub,hg,k,o⟩ := inverseOn hf inj
  let R := fun x y => ∃ i j, M.atPair g x i ∧ M.atPair g y j ∧ M.mem i j
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  obtain ⟨r,hr,e⟩ := binarySet d dr
  refine ⟨d,r,g,⟨sub,hr,⟨graph hg,?_⟩,k⟩,hg,o⟩
  intro x hx y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := o _ (ht _ (hg.2 _ hx).1 _ hy)
    exact ⟨i,hi,(e _ _ hi hx).mpr ⟨_,_,(hg.2 _ hi).2,(hg.2 _ hx).2,hy⟩,(hg.2 _ hi).2⟩
  rintro ⟨i,hi,l,p⟩
  obtain ⟨u,v,hu,hv,q⟩ := (e _ _ hi hx).mp l
  rw [(val (graph hg) hu).2,(val (graph hg) hv).2] at q
  rw [(val (graph hg) p).2]
  exact q

theorem Presentation.hc (h : Presentation M d r f) (hi : M.mem i d) :
    HC M (M.app f i) := by
  obtain ⟨sub,_,hf,inj⟩ := h
  obtain ⟨t,ht⟩ := rangeExists hf.1
  have m (j) (hj : M.mem j d) := (ht _).mpr ⟨_,hj,hf.1.2 _ hj⟩
  obtain ⟨b,hb⟩ := tcInside (hf.trans ht) (m _ hi)
  have step (x) (hx : M.mem x t) : ∃ y, M.mem y d ∧ M.atPair f y x := (ht _).mp hx
  have un (x) (_ : M.mem x t) (u v) (hu : M.mem u d) (hv : M.mem v d)
      (k : M.atPair f u x) (l : M.atPair f v x) : u = v :=
    inj _ _ hu hv ((val hf.1 k).2.symm.trans (val hf.1 l).2)
  obtain ⟨g,hg,k⟩ := makeGraph (P:=fun x y => M.atPair f y x) (by apply D.binary;fo) step un
  have inj' : M.InjOn g t := by
    intro x y hx hy eq
    exact (val hf.1 (k _ hx)).2.trans ((congrArg (M.app f) eq).trans (val hf.1 (k _ hy)).2.symm)
  exact ⟨_,hb,atMostTrans (subsetInj (hb.2.2 _ (m _ hi) (hf.trans ht)))
    (atMostTrans ⟨_,hg,inj'⟩ (subsetInj sub))⟩

theorem D.square {r d : α → M.obj} (hr : E.V r) (hd : E.V d) :
    D E (fun x => Square M (r x) (d x)) := by unfold Square;fo

theorem D.pres {d r f : α → M.obj} (hd : E.V d) (hr : E.V r) (hf : E.V f) :
    D E (fun x => Presentation M (d x) (r x) (f x)) := by
  unfold Presentation
  apply D.and (D.sub hd (E.constant _))
  apply D.and (D.square hr hd)
  let P := fun d f => ∀ x y t, M.mem x d → M.mem y d →
    M.atPair f x t → M.atPair f y t → x = y
  refine D.congr (P:=fun x => Fold M (d x) (r x) (f x) ∧ P (d x) (f x)) ?_ ?_
  · unfold P;repeat' first | apply D.fold | foStep
  intro x
  apply and_congr_right
  intro h
  constructor
  · intro k i j hi hj e
    apply k i j _ hi hj (h.1.2 _ hi)
    rw [e]
    exact h.1.2 _ hj
  exact fun k i j _ hi hj l m => k i j hi hj ((val h.1 l).2.symm.trans (val h.1 m).2)

end IU611.L
