import NeemanCongruence
import NeemanDifference
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T l r p q : M.obj}

/-- The raw equality test is exactly agreement of incoming membership
tests. The witness is an actual function of Q evaluated at a paired seed. -/
theorem test_extensionality (t : Terms M Q κ Λ E T)
    (c : Cube M κ Λ E F H) (rect : Rectangles M Q κ E F) (dom : TestDomain M Q κ F)
    (dec : Decoder M Q κ Λ E F l r) (h : Local M Q) (bounds : Bounds M Q) (kq : M.mem κ Q)
    (pt : M.mem p T) (qt : M.mem q T) :
    ShortExtenderRead M F p q true ↔
      ∀ u, M.mem u T → (ShortExtenderRead M F u p false ↔ ShortExtenderRead M F u q false) := by
  constructor
  · exact fun eq _ ut => (atomic_congruence t c rect dom pt qt ut eq).1
  intro same
  obtain ⟨f,a,rfl,v⟩ := entry t pt
  obtain ⟨g,b,rfl,w⟩ := entry t qt
  obtain ⟨d,A,B,dl,fa,fb,da,db⟩ := dec.cover _ _ v.2.1 w.2.1
  obtain ⟨_,_,pf,_,_⟩ := v.2.2
  obtain ⟨_,_,pg,_,_⟩ := w.2.2
  obtain ⟨u,uq,mu,read⟩ := separating_function h bounds kq v.1 w.1 dec.left dec.right
    dec.fst dec.snd pf.2.map pg.2.map
  have e : Entry M Q κ Λ E u d :=
    ⟨uq,dl,κ,Λ,⟨fun _ m => m,LevyGraph.of_map mu⟩,dec.full,dl⟩
  have k := triple_in v.2.1 w.2.1 dl
  have pair := c.meet k (c.sign k (c.binary _ _ fa 2 0)) (c.sign k (c.binary _ _ fb 2 1))
  have both := c.meet k (c.atomic k rect dom 2 0 e v false) (c.atomic k rect dom 2 1 e w false)
  have vals := c.meet k (c.valid k 0 v) (c.valid k 1 w)
  have eq := c.atomic k rect dom 0 1 v w true
  obtain ⟨x,xk,⟨la,rb⟩,⟨s,z⟩,⟨i,j⟩,u'⟩ :=
    c.realize (c.meet k pair (c.meet k both (c.meet k vals eq))) k
  exact u'.mpr (read _ (xk 2) _ _ _ _ (la.mp da) (rb.mp db) i j
    (s.symm.trans ((same _ (e.stock t)).trans z)))

end IU13B1.Neeman
