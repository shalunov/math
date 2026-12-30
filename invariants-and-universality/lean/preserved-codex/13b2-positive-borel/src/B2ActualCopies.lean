import B2MoveGrowth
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

/-- A request refers to its own enumeration, factor, root and attempt
    tree. Only requests arising from the prescribed construction need
    an answer from the branch theorem. -/
structure copyRequest (V : ZFCModel.{0}) where
  order : V.obj
  enumeration : V.obj
  arrows : V.obj
  stages : V.obj
  root : V.obj
  target : V.obj
  attempts : V.obj
  edges : V.obj
  valid : copyGameDiagram V order enumeration arrows stages root target attempts edges
  original : ∃ B, OriginalTreeDiagram V stages order arrows B
  forward : ∀ i j, V.atPair order i j → V.mem i j

def branchAnswers (V : ZFCModel.{0}) (tasks : Set (copyRequest V)) :=
  ∀ q ∈ tasks, ∃ σ, V.Map σ V.omega q.attempts ∧
    ∀ n, V.mem n V.omega → V.atPair q.edges (V.app σ (V.succ n)) (V.app σ n)

def copiedSection (V : ZFCModel.{0}) (tasks : Set (copyRequest V)) (γ T : V.obj) :=
  levelTree V γ T ∧ ∃ q ∈ tasks, ∃ R X W d Z,
    nodeEdges V Z R ∧ stagePattern V q.order q.arrows q.stages q.root T R X W d

theorem copiedSection.pass {tasks : Set (copyRequest V)} (h : copiedSection V tasks γ T)
    (b : branchAnswers V tasks) : treePass V γ T := by
  obtain ⟨l,q,v,R,X,W,d,Z,r,u⟩ := h
  obtain ⟨σ,m,s⟩ := b q v
  exact q.valid.projection (σ := σ) ⟨m,s⟩ u r l

def responseData (V : ZFCModel.{0}) (tasks : Set (copyRequest V))
    (γ : V.obj) (tree : V.obj → V.obj → V.obj) :=
  ∃ X a D₀ D₁ B, playMachine V X a D₀ D₁ ∧
    ∀ x y U, V.mem x (C V) → V.mem y (C V) →
      gamePath V X a D₀ D₁ x U → playRead V true U B y →
      copiedSection V tasks γ (tree x y)

theorem responseData.respond {tasks : Set (copyRequest V)} {tree : V.obj → V.obj → V.obj}
    (h : responseData V tasks γ tree) (b : branchAnswers V tasks) :
    replyWinsOn V (fun x y => treePass V γ (tree x y)) := by
  obtain ⟨X,a,D₀,D₁,B,m,s⟩ := h
  obtain ⟨f,c,t⟩ := m.strategy true B
  refine ⟨f,c,?_⟩
  intro x p
  obtain ⟨U,g,r⟩ := t _ p
  exact (s _ _ U p (c.1.2 _ p).1 g r).pass b


end IU13B2.Dyadic.InternalTree.Loom
