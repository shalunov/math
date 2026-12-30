import IU13BMountWitnessEdges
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

def Answers (p₀ : Policy e₁ Clock νH) (Γ : M.obj) :=
  ∀ h₀, ∀ r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M, Turn p₀ h₀ r₁ →
    ∀ X, M.Map X r₁.k Γ →
    Realized M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Tree r₁.k X r₁.u νL →
    ∃ d x g h p, M.atPair e₁.atoms.domain r₁.u d ∧
      M.mem (M.ordered (M.ordered r₁.s r₁.t) X) Tree ∧
      MovesAt a₁ νH d (M.succ r₁.k) g ∧ AcrossRanks a₁ (M.succ r₁.k) p query ∧
      ∀ z, M.mem z δ → ∃ τ w, M.mem z τ ∧
        ReadyReply e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h ∧
        Sliced a₁ (M.succ (M.succ νL)) h (M.succ (M.succ r₁.k)) τ (M.app e₁.payload w) ∧
        Edges p₀ r₁ d x τ w g p

theorem answers (p₀ : Policy e₁ Clock νH) (stable : Stable a₁)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (link : Attached e₁) (wood : Woodin M δ) (seven : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Answers p₀ Γ := by
  intro h₀ r₁ turn X vm row
  obtain ⟨d,x,τ,w,g,h,ud,node,cmp,stretch⟩ := turn.packet wood seven agree present tree empty vm row
  have kw := turn.legal.2.1
  obtain ⟨p,full⟩ := compile a₁ (M.laws.infinity.1.2 _ kw)
  refine ⟨d,x,g,h,p,ud,node,stretch,full,?_⟩
  intro z zd
  obtain ⟨ξ,v,zx,_,_,reply⟩ :=
    cmp.replies cf dt wood seven p₀.guard.gap p₀.guard.bound p₀.guard.above tree kw vm node stretch zd
  have span := reply.spans cf dt p₀.guard.bound p₀.guard.above kw
  have pos := span.position cf dt p₀.guard.bound p₀.guard.above reply.1 kw seven
  exact ⟨ξ,v,zx,reply,reply.slices cf dt p₀.guard.gap p₀.guard.bound kw,
    edges pos stable cf dt gap reply.1 vm link turn ud full⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
