import B2FullRequests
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
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {tasks : Set (copyRequest V)} {tree : V.obj → V.obj → V.obj}
variable {D' F' d' γ' : N₀.obj} {tree' : N₀.obj → N₀.obj → N₀.obj}

def failedResponse (V : ZFCModel.{0}) (tasks : Set (copyRequest V))
    (γ : V.obj) (tree : V.obj → V.obj → V.obj) :=
  ∃ X a D₀ D₁ B x y U, playMachine V X a D₀ D₁ ∧ V.mem x (C V) ∧ V.mem y (C V) ∧
    gamePath V X a D₀ D₁ x U ∧ playRead V true U B y ∧ ¬treePass V γ (tree x y) ∧
    levelTree V γ (tree x y) ∧ ∃ q ∈ tasks, gameRank q ∧ ∃ R Y W e Z,
      nodeEdges V Z R ∧ stagePattern V q.order q.arrows q.stages q.root (tree x y) R Y W e

theorem responseData.produce (h : responseData V tasks γ tree) (d : ∀ q ∈ tasks, properDiagram q) :
    replyWinsOn V (fun x y => treePass V γ (tree x y)) ∨ failedResponse V tasks γ tree := by
  obtain ⟨X,a,D₀,D₁,B,m,s⟩ := h
  obtain ⟨f,c,t⟩ := m.strategy true B
  by_cases y : ∀ x, V.mem x (C V) → treePass V γ (tree x (V.app f x))
  · exact .inl ⟨f,c,y⟩
  right
  by_contra l
  apply y
  intro x p
  obtain ⟨U,g,r⟩ := t _ p
  have u := (c.1.2 _ p).1
  obtain ⟨v,q,k,R,Y,W,e,Z,b,j⟩ := s _ _ U p u g r
  by_contra z
  exact l ⟨X,a,D₀,D₁,B,x,_,U,m,p,u,g,r,z,v,q,k,(d q k).reject j b v z,R,Y,W,e,Z,b,j⟩

theorem arenaData.normalize (h : arenaData V N₀ tasks D' F' γ γ' tree tree')
    (d : ∀ q ∈ tasks, properDiagram q) (n : ∀ q ∈ tasks, ¬gameRank q) :
    arenaData V N₀ (playedRequests V) D' F' γ γ' tree tree' := by
  obtain ⟨P,T,J,z,p,m,r⟩ := h
  refine ⟨P,T,J,z,p,?_,r⟩
  intro G K f A b l
  obtain ⟨X,a,D₀,D₁,B,c,s⟩ := m G K f A b l
  exact ⟨X,a,D₀,D₁,B,c,fun _ _ _ i j u v => (s _ _ _ i j u v).normalize d n⟩

end IU13B2.Dyadic.InternalTree.Loom
