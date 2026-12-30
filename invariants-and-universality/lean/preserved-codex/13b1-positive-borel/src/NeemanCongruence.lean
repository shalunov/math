import NeemanDiagram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T f g a b d p q u : M.obj}

def triple (M : ZFCModel.{0}) (a b d : M.obj) : Row M :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else d

theorem triple_in (al : M.mem a Λ) (bl : M.mem b Λ) (dl : M.mem d Λ) :
    Within M Λ (triple M a b d) := by
  intro i
  unfold triple
  split
  · exact al
  split
  · exact bl
  exact dl

theorem atomic_congruence (t : Terms M Q κ Λ E T)
    (c : Cube M κ Λ E F H) (r : Rectangles M Q κ E F) (dom : TestDomain M Q κ F)
    (pt : M.mem p T) (qt : M.mem q T) (ut : M.mem u T)
    (e : ShortExtenderRead M F p q true) :
    (ShortExtenderRead M F u p false ↔ ShortExtenderRead M F u q false) ∧
    (ShortExtenderRead M F p u false ↔ ShortExtenderRead M F q u false) := by
  obtain ⟨f,a,rfl,v⟩ := entry t pt
  obtain ⟨g,b,rfl,w⟩ := entry t qt
  obtain ⟨h,d,rfl,s⟩ := entry t ut
  have k := triple_in v.2.1 w.2.1 s.2.1
  have l := c.atomic k r dom 0 1 v w true
  have one := c.meet k (c.atomic k r dom 2 0 s v false) (c.atomic k r dom 2 1 s w false)
  have two := c.meet k (c.atomic k r dom 0 2 v s false) (c.atomic k r dom 1 2 w s false)
  obtain ⟨x,_,z,⟨a',b'⟩,p',q'⟩ := c.realize (c.meet k l (c.meet k one two)) k
  have eq : M.app f (x 0) = M.app g (x 1) := z.mp e
  exact ⟨a'.trans (by rw [eq];exact b'.symm),p'.trans (by rw [eq];exact q'.symm)⟩

/-- The two projected coordinate graphs and their actual binary images.
Only joint surjectivity on labels is needed. -/
structure Decoder (M : ZFCModel.{0}) (Q κ Λ E F l r : M.obj) : Prop where
  left : M.mem l Q
  right : M.mem r Q
  fst : M.Map l κ κ
  snd : M.Map r κ κ
  full : M.atPair E κ Λ
  cover : ∀ a b, M.mem a Λ → M.mem b Λ →
    ∃ d A B, M.mem d Λ ∧ M.atPair F l A ∧ M.atPair F r B ∧ M.atPair A d a ∧ M.atPair B d b

end IU13B1.Neeman
