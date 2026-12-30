import B2InsideGames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

def lineRequest (V : ZFCModel.{0}) (Y A : V.obj) :=
  (∀ x, V.mem x Y → orderEvent V Y (V.atPair A x)) ∧
    ∀ f, orderContinuous V Y f → orderEvent V Y (fun x => V.atPair A x (V.app f x))

theorem lineRequest.restrict (h : lineModel V X b Y) (t : lineRequest V Y A)
    (m : V.mem x Y) (n : V.mem y Y) :
    ∃ k U B, V.mem k V.omega ∧ isBand V b Y k U ∧ V.mem x U ∧ V.mem y U ∧
      bandRelation V b U A B ∧ closedTests V B ∧ vertical V B := by
  obtain ⟨i,p,r⟩ := h.cover m
  obtain ⟨j,q,s⟩ := h.cover n
  have above : ∃ k, V.mem k V.omega ∧ V.sub i k ∧ V.sub j k := by
    rcases ord_compare (ord_mem V.omega_ord p) (ord_mem V.omega_ord q) with e|e
    · exact ⟨i,p,fun _ u => u,e⟩
    exact ⟨j,q,(ord_mem V.omega_ord q).1 _ e,fun _ u => u⟩
  obtain ⟨k,a,d,e⟩ := above
  obtain ⟨U,w⟩ := isBand.exists V b Y k
  have l := (w x).mpr (r k d)
  obtain ⟨_,c⟩ := bandClamp.make h w a l
  obtain ⟨B,u⟩ := bandRelation.exists h U A
  have o := w.isOpen h a
  have f : lineTests V Y b A := fun _ v => orderEvent.line h (t.2 _ (v.ordered h))
  have g : lineVertical V Y b A := fun _ v => orderEvent.line h (t.1 _ v)
  exact ⟨k,U,B,a,w,l,(w _).mpr (s k e),u,u.tests h o c f,u.sections h o c g⟩

def samePair (V : ZFCModel.{0}) (I J P₀ : V.obj → Prop) (Q H π A : V.obj) :=
  ∃ f l R N, jointPlayers V I Q H π A f l R N ∧
    ∀ i, J i → ∃ Z, imageCut V I P₀ i Z ∧
      jointPlayers V (fun z => V.mem z Z) Q H π A f l R N

def bothAxes (V : ZFCModel.{0}) (I J P₀ : V.obj → Prop) (Q H : V.obj) :=
  ∀ π, Grid V π →
    (∀ A, ContinuousTests V A → vertical V A → samePair V I J P₀ Q H π A) ∧
    (∀ X b Y A, lineModel V X b Y → lineRequest V Y A →
      ∀ x y, V.mem x Y → V.mem y Y →
        ∃ k U B, V.mem k V.omega ∧ isBand V b Y k U ∧ V.mem x U ∧ V.mem y U ∧
          bandRelation V b U A B ∧ samePair V I J P₀ Q H π B)

theorem preservedInput.axes [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    {M : Presentation (internalOrder sys.iter.orderOn)}
    {g : Generic (internalOrder sys.iter.orderOn) S}
    {A γ Q H : (extension M g).obj} {J : V.obj → Prop}
    (p : preservedInput M g A γ B α β T k J Q H) :
    bothAxes (extension M g) (sharpMarkedGenericImage M g B) (checkedTail M g J k)
      (packetValue M g T) Q H := by
  intro π d
  constructor
  · exact fun _ t e => p.both d (closedTests.project sys hc M g (closedTests.cantor t) e)
  intro X b Y A a u x y m n
  obtain ⟨i,F,D,q,w,l,r,z,t,e⟩ := u.restrict a m n
  exact ⟨i,F,D,q,w,l,r,z,p.both d (closedTests.project sys hc M g t e)⟩

end IU13B2.Dyadic.InternalTree.Loom
