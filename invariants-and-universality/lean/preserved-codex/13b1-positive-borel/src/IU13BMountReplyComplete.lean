import IU13BMountReplyAdvancedStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem taken (stage : Staged e₁ (full_box p₀ h₀ r₁ U) α ρ d T j f μ V P' f' τ w r₁)
    (turn : Turn p₀ h₀ r₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (rm : M.mem R (M.app V μ)) (hit : M.mem w (M.app f' R))
    (ok : ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v)
    (leg : Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f') (shiftAnswer M f' r₁ w)) :
    M.mem U (M.app V μ) ∧
    ∀ flag want, Pick M Clock r₁.n flag want →
      ∃ b y, Taken p₀ h₀ r₁ f' P' w flag want b y := by
  have tr := stage.held.lev.trans stage.held.cf.1.1 (at_top _ _)
  have tp := stage.held.trans
  have el := stage.held.arrow
  obtain ⟨rows,extra⟩ := act_rows tr (offered_parts tr stage.keeps).1
  obtain ⟨um,lm,tm,im⟩ := offered_parts tr extra
  refine ⟨um,?_⟩
  intro flag want sel
  have fix := still stage turn cf dt ad
  obtain ⟨nt,fl,wa⟩ := fixed_choice stage turn cf dt ad sel
  obtain ⟨b,y,step⟩ := advanced el tr tp fix rows rm hit leg turn ok sel nt fl wa
  obtain ⟨sub,last⟩ := step.tape el tr tp rows tm
  obtain ⟨m,bit⟩ := step.input el tr tp rows im
  exact ⟨b,y,step,step.drop turn el tr tp fix rows.given lm,sub,last,m,bit⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
