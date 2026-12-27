import IU611DoubleCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

/-- The only varying parameter for local decoding is the entire root fibre.
    No representative of that fibre occurs in the definition. -/
def RootLabel (M : Sets.{u}) [ZF M] (p q u v w h y d i : M.obj) :=
  M.Ordinal i ∧ ∃ t Z j U b x, Seed M w d t ∧
    (∀ x, M.mem x Z ↔ Inner M t x ∧ M.atPair q x h) ∧
    j = M.ordered u v ∧ U = M.ordered j Z ∧ Inner M t U ∧
    LocalAt M t U i b ∧ M.mem x b ∧ ∀ z, M.mem z b → M.atPair p z y

theorem rootLabelD {p q u v w h y d i : α → M.obj} (hp : E.V p) (hq : E.V q)
    (hu : E.V u) (hv : E.V v) (hw : E.V w) (hh : E.V h)
    (hy : E.V y) (hd : E.V d) (hi : E.V i) :
    L.D E (fun a => RootLabel M (p a) (q a) (u a) (v a) (w a) (h a) (y a) (d a) (i a)) := by
  unfold RootLabel;repeat' first | apply seedD | apply localD | apply L.D.inner | foStep

theorem rootLabelUnique (g : GraphOn M p c) (a : RootLabel M p q u v w h x d i)
    (b : RootLabel M p q u v w h y d i) : x = y := by
  obtain ⟨o,_,_,_,_,_,_,s,ez,rfl,rfl,l,f,m,k⟩ := a
  obtain ⟨_,_,_,_,_,_,_,s',ez',rfl,rfl,_,f',_,k'⟩ := b
  obtain rfl := tcUnique s s'
  obtain rfl := z.ext _ _ (fun i => (ez i).trans (ez' i).symm)
  obtain rfl := localUnique s.2.1 l o f f'
  exact (val g (k _ m)).2.trans (val g (k' _ m)).2.symm

theorem fibreInModel (g : GraphOn M q c) (e : Kernel M c q r)
    (l : Restricts J c r C R) (mx : N.mem X C) :
    ∃ Z, N.mem X Z ∧ N.sub Z C ∧ (∀ x y, N.mem x Z → N.mem y Z → N.atPair R x y) ∧
      ∀ x, M.mem x (J.up Z) ↔ (∃ Y, J.up Y = x) ∧ M.atPair q x (M.app q (J.up X)) := by
  obtain ⟨Z,h⟩ := separate C (P:=fun y => N.atPair R y X) (by repeat' foStep)
  have cx := (l.2.2.1 _).mp mx
  have edge {Y} (m : N.mem Y C) : N.atPair R Y X ↔ M.app q (J.up Y) = M.app q (J.up X) :=
    (l.2.2.2 _ _ m mx).trans (e.2 _ _ ((l.2.2.1 _).mp m) cx)
  refine ⟨Z,(h _).mpr ⟨mx,(edge mx).mpr rfl⟩,fun _ m => ((h _).mp m).1,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a,b⟩ := (h _).mp hx
    obtain ⟨d,k⟩ := (h _).mp hy
    exact (l.2.2.2 _ _ a d).mpr ((e.2 _ _ ((l.2.2.1 _).mp a) ((l.2.2.1 _).mp d)).mpr
      (((edge a).mp b).trans ((edge d).mp k).symm))
  intro x
  constructor
  · intro m
    obtain ⟨Y,hy,rfl⟩ := (J.members _ _).mp m
    obtain ⟨b,k⟩ := (h _).mp hy
    exact ⟨⟨_,rfl⟩,((edge b).mp k) ▸ g.2 _ ((l.2.2.1 _).mp b)⟩
  rintro ⟨⟨Y,rfl⟩,k⟩
  obtain ⟨b,u⟩ := val g k
  have d := (l.2.2.1 _).mpr b
  exact (J.members _ _).mpr ⟨_,(h _).mpr ⟨d,(edge d).mpr u.symm⟩,rfl⟩

end IU611.Fusion
