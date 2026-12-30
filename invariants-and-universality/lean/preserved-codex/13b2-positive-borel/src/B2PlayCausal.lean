import B2PlayOutput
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

theorem playMachine.strategy (p : playMachine V X a D₀ D₁) (r : Bool) (B : V.obj) :
    ∃ f, causalTable V r f ∧ ∀ x, V.mem x (C V) → ∃ U,
      gamePath V X a D₀ D₁ x U ∧ playRead V r U B (V.app f x) := by
  obtain ⟨f,m,z⟩ := p.outputs r B
  refine ⟨f,⟨m,?_⟩,z⟩
  intro n i x y l h v
  obtain ⟨u,q,s⟩ := z _ l
  obtain ⟨w,t,b⟩ := z _ h
  have j : V.mem (seenLength V r n) V.omega := by
    cases r
    · exact i
    exact V.laws.infinity.1.2 _ i
  rw [s.bit q i,b.bit t i,gamePath.prefix p q t _ j v]

theorem playMachine.meet {Y c F G : V.obj} (p : playMachine V X a D₀ D₁)
    (q : playMachine V Y c F G) (B D : V.obj) :
    ∃ x y U W, V.mem x (C V) ∧ V.mem y (C V) ∧
      gamePath V X a D₀ D₁ y U ∧ playRead V false U B x ∧
      gamePath V Y c F G x W ∧ playRead V true W D y := by
  obtain ⟨f,m,l⟩ := p.strategy false B
  obtain ⟨g,n,h⟩ := q.strategy true D
  obtain ⟨x,y,i,j,e,s⟩ := internal_strategies_meet m n
  obtain ⟨u,r,v⟩ := l y j
  obtain ⟨w,t,k⟩ := h x i
  exact ⟨x,y,u,w,i,j,r,e ▸ v,t,s ▸ k⟩

end IU13B2.Dyadic.InternalTree.Loom
