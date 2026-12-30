import B2RoleData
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

/-- Construction inputs for one game. The two alternatives are local
    translations of actual policies of the same auxiliary arena. -/
def arenaData (V E : ZFCModel.{0}) (tasks : Set (copyRequest V)) (D F : E.obj)
    (γ : V.obj) (γ' : E.obj) (tree : V.obj → V.obj → V.obj) (tree' : E.obj → E.obj → E.obj) :=
  ∃ P T J z, V.mem z P ∧
    (∀ G K f A q, openPlan V P T J z G K f A q → responseData V tasks γ tree) ∧
    (∀ G A f, closedPlan V P T J z G A f → challengeData E D F γ' tree')

variable {E' : ZFCModel.{0}} {tasks : Set (copyRequest V)} {D' F' γ' η' : E'.obj}
variable {t₁ t₂ : V.obj → V.obj → V.obj} {u₁ u₂ : E'.obj → E'.obj → E'.obj}

theorem arenaData.translate (p : arenaData V E' tasks D' F' γ γ' t₁ u₁) :
    responseData V tasks γ t₁ ∨ challengeData E' D' F' γ' u₁ := by
  obtain ⟨P,T,J,z,q,b,c⟩ := p
  rcases legal_plans (T := T) (J := J) q with ⟨_,_,_,_,_,h⟩|⟨_,_,_,h⟩
  · exact .inl (b _ _ _ _ _ h)
  exact .inr (c _ _ _ h)

theorem arenaData.negative (p : arenaData V E' tasks D' F' γ γ' t₂ u₂)
    (b : branchAnswers V tasks) (m : moveAlphabet E' D' F')
    (a : ∀ x y, V.mem x (C V) → V.mem y (C V) → treePass V γ (t₂ x y) → ¬V.atPair R x y) :
    replyWinsOn V (fun x y => ¬V.atPair R x y) ∨
    leadWinsOn E' (fun x y => ¬treePass E' γ' (u₂ x y)) := by
  rcases p.translate with q|q
  · obtain ⟨g,c,r⟩ := q.respond b
    exact .inl ⟨g,c,fun x h => a _ _ h (c.1.2 _ h).1 (r _ h)⟩
  exact .inr (q.lead m)

theorem arenaData.positive {d' : E'.obj}
    (p : arenaData V E' tasks D' F' γ γ' (fun x y => t₁ y (V.app d x))
      (fun x y => u₁ y (E'.app d' x)))
    (b : branchAnswers V tasks) (m : moveAlphabet E' D' F')
    (q : dropped V d) (q' : dropped E' d')
    (a : ∀ x y, V.mem x (C V) → V.mem y (C V) → treePass V γ (t₁ x y) → V.atPair R x y) :
    leadWinsOn V (V.atPair R) ∨ replyWinsOn E' (fun x y => ¬treePass E' γ' (u₁ x y)) := by
  rcases p.translate with r|r
  · exact .inl (r.after_padding b q (fun x y l j => a _ _ j (q.1.2 _ l).1))
  exact .inr (r.after_drop m q' (fun _ _ _ _ v => v))


end IU13B2.Dyadic.InternalTree.Loom
