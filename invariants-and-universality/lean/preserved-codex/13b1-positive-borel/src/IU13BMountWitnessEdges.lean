import IU13BMountWitnessMoves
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

def Edges (p₀ : Policy e₁ Clock νH) (r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M)
    (d x τ w g p : M.obj) :=
  ∀ z, M.mem z δ → ∃ ρ i α E P T c j a y C B J f, M.mem z ρ ∧ M.mem τ ρ ∧
    Inaccessible M ρ ∧ M.mem ρ i ∧ Inaccessible M i ∧ M.mem i α ∧ M.mem α δ ∧ Inaccessible M α ∧
    Transport a₁ νH g (M.succ r₁.k) d i α E P T c j a (M.app e₁.lang x) y C B (M.app e₁.payload x) J ∧
    RecordAt a₁ r₁.k w νH a ∧
    ∀ U, ∃ μ V P' f' R,
      Staged e₁ (offered M U p₀.filter e₁.atoms.subtype r₁.u) α ρ d T j f μ V P' f' τ w r₁ ∧
      ReadsUntil a₁ νH (M.succ r₁.k) ρ a (M.app e₁.lang x) y (M.app e₁.payload x) J f' ∧
      M.mem R (M.app V μ) ∧ M.mem w (M.app f' R) ∧
      (∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v) ∧
      IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms e₁ f') (shiftAnswer M f' r₁ w) ∧
      IU13B2.Dyadic.InternalTree.Loom.GStarI (shiftedAtoms (e₁.selected p₀.filter) f') (shiftAnswer M f' r₁ w)

theorem edges (pos : Position e₁ r₁ νH d x τ w g)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (vm : M.Map X r₁.k Γ)
    (link : Attached e₁) (turn : Turn p₀ h₀ r₁) (ud : M.atPair e₁.atoms.domain r₁.u d)
    (full : AcrossRanks a₁ (M.succ r₁.k) p query) :
    Edges p₀ r₁ d x τ w g p := by
  intro z zd
  obtain ⟨ρ,i,α,E,l,m,P,T,c,j,a,y,C,B,J,f,zr,tr,reg,wr,_,ri,mi,it,trans,_,all⟩ := pos _ zd
  have rd := a₁.inc.1.1.1 _ it.id _ ri
  obtain ⟨_,kw,_,ut,ua,_⟩ := turn.legal
  have bt := p₀.guard.bound
  refine ⟨ρ,i,α,E,P,T,c,j,a,y,C,B,J,f,zr,tr,reg,ri,mi,it.above,it.inside,it.inaccessible,trans,
    chosen cmp kw vm bt gap rd reg tr trans.lower.padded,?_⟩
  intro U
  obtain ⟨μ,V,P',f',stage,read⟩ := all (offered M U p₀.filter e₁.atoms.subtype r₁.u)
  obtain ⟨R,rm,hit,ok⟩ :=
    screened stage stable cf dt it.inside bt p₀.guard.above gap wr tr trans read cmp kw vm ua full
  exact ⟨μ,V,P',f',R,stage,read,rm,hit,ok,
    moves stage cmp link kw ut ud ua full rm hit ok cf dt it.inside p₀.choices⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
