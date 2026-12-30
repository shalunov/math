import B2PlayCausal
import RelayAttemptIterabilityNative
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

def nodeEdges (V : ZFCModel.{0}) (Q R : V.obj) :=
  ∀ z, V.mem z R ↔ ∃ a b, V.mem a Q ∧ V.mem b Q ∧ z = V.pair a b ∧ V.sub a b

theorem nodeEdges.exists_edges (V : ZFCModel.{0}) (Q : V.obj) :
    ∃ R, nodeEdges V Q R := by
  obtain ⟨R,h⟩ := V.cut (V.power Q) (V.env Q)
    (fun s => ∃ a b, V.mem a (s 1) ∧ V.mem b (s 1) ∧
      (∀ t, V.mem t (s 0) ↔ t = a ∨ t = b) ∧
      ∀ t, V.mem t a → V.mem t b) (by sets16410)
  refine ⟨R,fun z => (h z).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,a,b,i,j,q,u⟩
    exact ⟨a,b,i,j,V.laws.ext _ _ (fun t => (q t).trans (V.laws.pair_spec a b t).symm),u⟩
  rintro ⟨a,b,i,j,rfl,l⟩
  refine ⟨(V.laws.power_spec _ _).mpr ?_,a,b,i,j,V.laws.pair_spec a b,l⟩
  intro t m
  rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
  · exact i
  exact j

theorem nodeEdges.compare (h : nodeEdges V Q R) (z : V.mem c R)
    (i : V.mem a c) (j : V.mem b c) : V.sub a b ∨ V.sub b a := by
  obtain ⟨x,y,_,_,rfl,s⟩ := (h _).mp z
  rcases (V.laws.pair_spec _ _ _).mp i with rfl|rfl <;>
    rcases (V.laws.pair_spec _ _ _).mp j with rfl|rfl
  · exact .inl (fun _ p => p)
  · exact .inl s
  · exact .inr s
  exact .inl (fun _ p => p)

theorem copied_member (h : AttemptAtomic V f D Q) (i : V.mem a D) (j : V.mem b D)
    (m : V.mem a b) : V.mem (V.app f a) (V.app f b) :=
  (h.2 _ _ _ _ (h.1.map.2 _ i).2 (h.1.map.2 _ j).2).2.mp m

theorem nodeEdges.of_copy {Z : V.obj} (h : nodeEdges V Z R) (m : AttemptAtomic V f D Q)
    (i : V.mem a D) (j : V.mem b D) (k : V.mem c D) (l : V.mem u D)
    (x : V.mem a c) (y : V.mem b c) (z : V.mem c u) (e : V.app f u = R) :
    V.sub (V.app f a) (V.app f b) ∨ V.sub (V.app f b) (V.app f a) :=
  h.compare (e ▸ copied_member m k l z) (copied_member m i k x) (copied_member m j k y)


end IU13B2.Dyadic.InternalTree.Loom
