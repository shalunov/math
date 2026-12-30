import B2WordUnion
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
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

structure copyGameRun (V : ZFCModel.{0}) (I J L π Q P G : V.obj) : Prop where
  path : V.Map P V.omega V.omega
  base : V.app P V.empty = V.empty
  legal : ∀ k l, V.mem l V.omega → V.mem k l → V.atPair I (V.app P k) (V.app P l)
  graph : ∃ H, V.Map G V.omega H
  atomic : ∀ k, V.mem k V.omega → AttemptAtomic V (V.app G k) (V.app L (V.app P k)) Q
  commute : ∀ k l, V.mem l V.omega → V.mem k l → ∀ f x y,
    V.atPair J (V.ordered (V.app P k) (V.app P l)) f → V.atPair f x y →
    V.mem x (V.app L (V.app P k)) → V.mem y (V.app L (V.app P l)) →
    V.app (V.app G k) x = V.app (V.app G l) y
  root : V.sub (V.app G V.empty) π

structure copyGameDiagram (V : ZFCModel.{0}) (I E J L π Q ℛ μ : V.obj) : Prop where
  nodes : ∀ X, V.mem X ℛ → ActualAttemptNode V V.omega V.empty I E J π Q X
  order : ∀ X Y, V.mem X ℛ → V.mem Y ℛ → (V.atPair μ X Y ↔ ActualAttemptExtends V X Y)
  stages : ∃ U, V.Map L V.omega U
  enums : ∀ i, V.mem i V.omega → ∃ e, V.atPair E i e ∧
    V.Map e V.omega (V.app L i) ∧ V.Onto e V.omega (V.app L i)
  unique : ∀ i e e', V.atPair E i e → V.atPair E i e' → e = e'
  region : ∃ A, ∀ i, V.mem i V.omega → V.sub (V.app L i) A
  original : V.Map π (V.app L V.empty) Q

def copyGameBranch (V : ZFCModel.{0}) (ℛ μ σ : V.obj) :=
  V.Map σ V.omega ℛ ∧ ∀ n, V.mem n V.omega → V.atPair μ (V.app σ (V.succ n)) (V.app σ n)

theorem copyGameDiagram.run (d : copyGameDiagram V I E J L π Q ℛ μ)
    (b : copyGameBranch V ℛ μ σ) : ∃ P G, copyGameRun V I J L π Q P G := by
  obtain ⟨_,l⟩ := d.stages
  obtain ⟨_,a⟩ := d.region
  obtain ⟨P,C,G,p,t,r,g,m,c,z⟩ := actual_attempt_branch_copy d.nodes d.order
    b.1 b.2 l d.enums d.unique a
  exact ⟨P,G,p,t,r,⟨C,g⟩,m,c,z⟩

def atStage (V : ZFCModel.{0}) (I J L π i u y : V.obj) :=
  V.mem u (V.app L i) ∧ ∃ x, V.mem x (V.app L V.empty) ∧ V.atPair π x y ∧
    (i = V.empty → u = x) ∧ (V.atPair I V.empty i →
      ∃ f, V.atPair J (V.ordered V.empty i) f ∧ V.atPair f x u)

theorem copyGameRun.start (p : copyGameRun V I J L π Q P G)
    (o : V.Map π (V.app L V.empty) Q) (h : V.mem x (V.app L V.empty)) :
    V.app (V.app G V.empty) x = V.app π x := by
  have a := p.atomic _ V.laws.infinity.1.1
  rw [p.base] at a
  exact (map_at o (p.root _ (a.1.map.2 _ h).2)).symm


end IU13B2.Dyadic.InternalTree.Loom
