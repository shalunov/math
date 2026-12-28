import RelayRowEvaluation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def rowHit (V : ZFCModel.{0}) (X N p : V.obj) :=
  ∃ x, V.mem x X ∧ V.atPair N x p

def nodeHit (V : ZFCModel.{0}) (P L X N t : V.obj) :=
  ∃ p, V.mem p P ∧ V.atPair L t p ∧ rowHit V X N p

def rowDecision (V : ZFCModel.{0}) (P L X N t : V.obj) :=
  nodeHit V P L X N t ∨ ¬ ∃ s, V.mem s P ∧ V.atPair L s t ∧ nodeHit V P L X N s

theorem ciRowHit (X N p : Nat) : codesIn (fun V _ r => rowHit V (r X) (r N) (r p)) :=
  ciBex X (ciEntry (N+1) 0 (p+1))

theorem ciNodeHit (P L X N t : Nat) : codesIn (fun V _ r =>
    nodeHit V (r P) (r L) (r X) (r N) (r t)) :=
  ciBex P (ciAnd (ciEntry (L+1) (t+1) 0) (ciRowHit (X+1) (N+1) 0))

theorem ciDecisionRow (P L X N t : Nat) : codesIn (fun V _ r =>
    rowDecision V (r P) (r L) (r X) (r N) (r t)) :=
  ciOr (ciNodeHit P L X N t) (ciNot (ciBex P
    (ciAnd (ciEntry (L+1) 0 (t+1)) (ciNodeHit (P+1) (L+1) (X+1) (N+1) 0))))

theorem ciRowDecisions : codesIn (fun V _ r =>
    ∀ t, V.mem t (r 0) ↔ V.mem t (r 1) ∧ rowDecision V (r 1) (r 2) (r 3) (r 4) t) := by
  apply ciChange (ciAll (ciIff (ciMem 0 1) (ciAnd (ciMem 0 2) (ciDecisionRow 2 3 4 5 0))))
  intro V H h r m
  exact ⟨fun b t => ⟨fun i => (b _ (h _ (m 0) _ i)).mp i,
    fun i => (b _ (h _ (m 1) _ i.1)).mpr i⟩,fun b t _ => b t⟩

theorem ciRowWitness : codesIn (fun V _ r =>
    V.mem (r 0) (r 1) ∧ V.atPair (r 2) (r 5) (r 0) ∧ rowHit V (r 3) (r 4) (r 0)) :=
  ciAnd (ciMem 0 1) (ciAnd (ciEntry 2 5 0) (ciRowHit 3 4 0))

theorem ciPoint : codesIn (fun V _ r => ∀ t, V.mem t (r 0) ↔ t = r 1) := by
  apply ciChange (ciAll (ciIff (ciMem 0 1) (ciEq 0 2)))
  intro V H h r m
  exact ⟨fun b t => ⟨fun i => (b _ (h _ (m 0) _ i)).mp i,
    fun i => (b _ (i ▸ m 1)).mpr i⟩,fun b t _ => b t⟩

theorem ciCommonSet : codesIn (fun V _ r =>
    ∀ t, V.mem t (r 0) ↔ V.mem t (r 1) ∧ V.atPair (r 2) t (r 3) ∧ V.atPair (r 2) t (r 4)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 1) (ciAnd (ciMem 0 2)
    (ciAnd (ciEntry 3 0 4) (ciEntry 3 0 5)))))
  intro V H h r m
  exact ⟨fun b t => ⟨fun i => (b _ (h _ (m 0) _ i)).mp i,
    fun i => (b _ (h _ (m 1) _ i.1)).mpr i⟩,fun b t _ => b t⟩

noncomputable def rowRequests := asks ciRowDecisions ++ (asks ciRowWitness ++
  (asks ciPoint ++ asks ciCommonSet))

end IU13B2.Dyadic.InternalTree.Loom
