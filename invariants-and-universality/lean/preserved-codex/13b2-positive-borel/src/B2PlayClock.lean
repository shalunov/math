import B2Remaining
import RelayGStarTypedNative
import RelayWoodinCollapseMovesNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}

/-- One turn, with the actual internal round number carried in the state. -/
def turnAt (V : ZFCModel.{0}) (D₀ D₁ x n a b : V.obj) :=
  (V.mem n x ∧ V.atPair D₁ a b) ∨ (¬V.mem n x ∧ V.atPair D₀ a b)

def gamePath (V : ZFCModel.{0}) (X a D₀ D₁ x U : V.obj) :=
  V.Map U V.omega X ∧ V.atPair U V.empty a ∧
    ∀ n, V.mem n V.omega → ∀ b c, V.atPair U n b → V.atPair U (V.succ n) c →
      turnAt V D₀ D₁ x n b c

structure playMachine (V : ZFCModel.{0}) (X a D₀ D₁ : V.obj) : Prop where
  start : V.mem a X
  zero : V.Map D₀ X X
  one : V.Map D₁ X X

theorem playMachine.turn (p : playMachine V X a D₀ D₁) (b₀ : V.mem b X) (x n : V.obj) :
    ∃ y, V.mem y X ∧ turnAt V D₀ D₁ x n b y := by
  by_cases h : V.mem n x
  · exact ⟨_,(p.one.2 b b₀).1,.inl ⟨h,(p.one.2 b b₀).2⟩⟩
  exact ⟨_,(p.zero.2 b b₀).1,.inr ⟨h,(p.zero.2 b b₀).2⟩⟩

theorem playMachine.clock (p : playMachine V X a D₀ D₁)
    (w : V.Product V.omega X P) (x : V.obj) :
    ∃ L, V.Map L P P ∧ ∀ u, V.mem u P →
      ∃ n b c, V.mem n V.omega ∧ V.mem b X ∧ u = V.ordered n b ∧
        V.app L u = V.ordered (V.succ n) c ∧ turnAt V D₀ D₁ x n b c := by
  obtain ⟨_,s⟩ := V.relate P P (push V.omega (push X (push D₀ (push D₁ (V.env x)))))
    (fun t => ∃ n b c, V.mem n (t 2) ∧ V.mem b (t 3) ∧ t 0 = V.ordered n b ∧
      (∃ j, j = V.succ n ∧ t 1 = V.ordered j c) ∧ turnAt V (t 4) (t 5) (t 6) n b c)
    (by unfold turnAt; sets16410)
  obtain ⟨L,l,m⟩ := select s (by
    intro u i
    obtain ⟨n,b,h,k,rfl⟩ := (w _).mp i
    obtain ⟨c,m,v⟩ := p.turn k x n
    exact ⟨_,(w _).mpr ⟨_,_,V.laws.infinity.1.2 _ h,m,rfl⟩,n,b,c,h,k,rfl,⟨_,rfl,rfl⟩,v⟩)
  refine ⟨L,l,?_⟩
  intro u i
  obtain ⟨n,b,c,r,t,e,⟨_,rfl,q⟩,v⟩ := m _ i
  exact ⟨n,b,c,r,t,e,q,v⟩

end IU13B2.Dyadic.InternalTree.Loom
