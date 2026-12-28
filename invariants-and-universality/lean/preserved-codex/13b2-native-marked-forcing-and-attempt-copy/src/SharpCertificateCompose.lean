import SharpMarkedAtomicRow
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

abbrev SharpRelation (V : ZFCModel.{0}) := V.obj → V.obj → V.obj → Prop

def sharpRefinementClosure (O : IU11121.Forcing.Order V.toSets)
    (R : SharpRelation V) : SharpRelation V :=
  fun p x y => ∃ q, IU11121.Forcing.Refines O p q ∧ (R q x y ∨ R q y x)

theorem sharp_refines_trans {p q r : V.obj} (pq : IU11121.Forcing.Refines O p q)
    (qr : IU11121.Forcing.Refines O q r) : IU11121.Forcing.Refines O p r :=
  ⟨pq.1,qr.2.1,O.trans pq.1 pq.2.1 qr.2.1 pq.2.2 qr.2.2⟩

theorem sharp_refinement_closure_mono {R : SharpRelation V} {p q x y : V.obj}
    (h : sharpRefinementClosure O R q x y) (r : IU11121.Forcing.Refines O p q) :
    sharpRefinementClosure O R p x y :=
  ⟨_,sharp_refines_trans r h.choose_spec.1,h.choose_spec.2⟩

theorem sharp_refinement_closure_swap {R : SharpRelation V} {p x y : V.obj}
    (h : sharpRefinementClosure O R p x y) : sharpRefinementClosure O R p y x :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.symm⟩

theorem sharp_refinement_closure_postfixed {R : SharpRelation V} (h : sharpPostfixed (O := O) R) :
    sharpPostfixed (O := O) (sharpRefinementClosure O R) := by
  have one (p x y : V.obj) (xy : sharpRefinementClosure O R p x y) :
      IU11121.Forcing.Forward O (sharpRefinementClosure O R) p x y := by
    obtain ⟨q,pq,raw⟩ := xy
    have f : IU11121.Forcing.Forward O R q x y := raw.elim (fun r => (h _ _ _ r).1) (fun r => (h _ _ _ r).2)
    intro r a rp en
    obtain ⟨s,b,sr,eb,ab⟩ := f r a (sharp_refines_trans rp pq) en
    exact ⟨s,b,sr,eb,s,⟨sr.1,sr.1,O.refl s sr.1⟩,.inl ab⟩
  exact fun p x y xy => ⟨one p x y xy,one p y x (sharp_refinement_closure_swap xy)⟩

def sharpComposeClosure (O : IU11121.Forcing.Order V.toSets)
    (R : SharpRelation V) : SharpRelation V :=
  fun p x z => ∃ y, sharpRefinementClosure O R p x y ∧ sharpRefinementClosure O R p y z

theorem sharp_compose_closure_postfixed {R : SharpRelation V} (h : sharpPostfixed (O := O) R) :
    sharpPostfixed (O := O) (sharpComposeClosure O R) := by
  have hh := sharp_refinement_closure_postfixed h
  have one (p x z : V.obj) (xz : sharpComposeClosure O R p x z) :
      IU11121.Forcing.Forward O (sharpComposeClosure O R) p x z := by
    obtain ⟨y,xy,yz⟩ := xz
    intro q a qp ea
    obtain ⟨r,b,rq,eb,ab⟩ := (hh p x y xy).1 q a qp ea
    obtain ⟨s,c,sr,ec,bc⟩ := (hh p y z yz).1 r b (sharp_refines_trans rq qp) eb
    exact ⟨s,c,sharp_refines_trans sr rq,ec,b,sharp_refinement_closure_mono ab sr,bc⟩
  rintro p x z ⟨y,xy,yz⟩
  exact ⟨one p x z ⟨y,xy,yz⟩,one p z x
    ⟨y,sharp_refinement_closure_swap yz,sharp_refinement_closure_swap xy⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
