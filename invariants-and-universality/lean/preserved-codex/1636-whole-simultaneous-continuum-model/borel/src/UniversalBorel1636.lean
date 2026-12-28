import RectanglePull1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

open IU16410 (Sets)
open IU1634.Syntax.LMSW (Product)

def Relation (N : Sets.{0}) (X Z D R : N.obj) :=
  N.sub R Z ∧
  (∀ x y, N.mem x X → N.mem y X → (N.atPair R x y ↔ N.mem N.empty (N.app D (N.ordered x y)))) ∧
  (∀ C, Algebra N X Z C → N.mem R C) ∧
  ∀ K, N.AtMost K X → ∀ A, ∃ L M, N.Map L K X ∧ N.Map M K X ∧
    ∀ x y, N.mem x K → N.mem y K → (N.atPair A x y ↔ N.atPair R (N.app L x) (N.app M y))

def BinaryFace (N : Sets.{0}) :=
  (∀ K, N.AtMost K (N.power N.omega) → Kunen N K) ∧
  ∃ Z D R, Product N Z (N.power N.omega) (N.power N.omega) ∧
    Square N (N.power N.omega) Z D ∧ Syntax.LMSW.Sigma N (N.power N.omega) Z D ∧
    Syntax.LMSW.Borel N (N.power N.omega) Z D ∧ Relation N (N.power N.omega) Z D R

theorem binary_face (w : Displays V) : BinaryFace V.toSets := by
  obtain ⟨Z,D,b,s,t⟩ := w
  have e := V.laws.infinity.1.1
  have f := factors b s e
  have g := bits_borel b t
  obtain ⟨R,r⟩ := V.defineSet Z (fun p => V.mem V.empty (V.ev D p)) (by cells1634)
  have a : V.sub R Z := fun _ i => ((r _).mp i).1
  have j (x y) (hx : V.mem x (Cantor V)) (hy : V.mem y (Cantor V)) :
      V.atPair R x y ↔ V.mem V.empty (V.app D (V.ordered x y)) := by
    have m := pair_of b hx hy
    unfold Sets.atPair
    rw [r,and_iff_right m,ev_map s.1 m]
  refine ⟨fun _ u => kunen t f e u,Z,D,R,b,s,t,g,a,j,?_,?_⟩
  · intro C c
    obtain ⟨A,h,k⟩ := g _ e C c
    have eq : A = R := by
      apply V.laws.ext
      intro u
      by_cases hu : V.mem u Z
      · obtain ⟨x,y,hx,hy,rfl⟩ := (b _).mp hu
        exact (k _ _ hx hy).trans (j _ _ hx hy).symm
      exact iff_of_false (fun z => hu ((V.laws.power_spec _ _).mp (c.1 _ h) _ z))
        (fun z => hu (a _ z))
    exact eq ▸ h
  intro K u A
  obtain ⟨L,M,l,m,k⟩ := f _ u A
  exact ⟨L,M,l,m,fun _ _ hx hy => (k _ _ hx hy).trans (j _ _ (l.2 _ hx).1 (m.2 _ hy).1).symm⟩

end BorelHosts
end IU1636.Relative
