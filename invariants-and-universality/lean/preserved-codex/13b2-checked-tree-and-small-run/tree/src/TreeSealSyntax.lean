import TreeSeal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace

theorem dSeal (V : ZFCModel.{0}) (o c P Q N a B u : Nat) :
    V.D (fun e => Seal V (e o) (e c) (e P) (e Q) (e N) (e a) (e B) (e u)) := by
  unfold Seal Sample Fixed Single StemAt Support Clash Witness Has
  repeat first | apply dDefeat | apply D.atPair | apply D.orderedEq | apply D.equal
               | apply D.atom | apply D.sub | apply D.both | apply D.either | apply D.neg
               | apply D.imp | apply D.every | apply D.some

def Depot (V : ZFCModel.{0}) (o c P Q N Y : V.obj) :=
  ∀ a, V.mem a Y ↔ V.mem a P ∧ ∃ B u, V.mem u Q ∧ Seal V o c P Q N a B u

theorem dDepot (V : ZFCModel.{0}) (o c P Q N Y : Nat) :
    V.D (fun e => Depot V (e o) (e c) (e P) (e Q) (e N) (e Y)) := by
  unfold Depot
  repeat first | apply dSeal | apply D.atom | apply D.iff | apply D.both | apply D.every | apply D.some

theorem depot (W : Stock V) (N : V.obj) :
    ∃ Y, Depot V V.omega (C V) (pres V).carrier W.Q N Y := by
  obtain ⟨Y,t⟩ := V.cut (pres V).carrier (push V.omega (push (C V) (push (pres V).carrier
    (push W.Q (V.env N)))))
    (fun e => ∃ B u, V.mem u (e 4) ∧ Seal V (e 1) (e 2) (e 3) (e 4) (e 5) (e 0) B u)
    (by apply D.some; apply D.some; apply D.both; apply D.atom; apply dSeal)
  exact ⟨_,t⟩

theorem depot_dense (e : Depot V V.omega (C V) (pres V).carrier W.Q N Y) :
    DenseIn V (pres V).carrier Y := by
  refine ⟨fun _ u => ((e _).mp u).1,?_⟩
  intro p m
  obtain ⟨a,_,_,v,k,t⟩ := sealing W N (((pres V).valid _).mp m)
  exact ⟨a,(e _).mpr ⟨((pres V).valid _).mpr v.1,_,_,k,t⟩,v.2.2⟩

end IU13B2.Dyadic.InternalTree
