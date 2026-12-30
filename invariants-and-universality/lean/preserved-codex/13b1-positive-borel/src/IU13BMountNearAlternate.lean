import IU13BMountNearReenter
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

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' E' B' : M.obj}

variable {I₀ : M.obj}
def Alternates (p₀ : Policy e₁ Clock νH) (I₀ Γ : M.obj) :=
  ∀ h₀ r₁ r₂, Turn p₀ h₀ r₁ → M.mem (ready M h₀) I₀ → r₁.k ≠ M.empty →
    M.atPair (M.app p₀.book.Tape h₀) r₁.l (Loom.packet r₂) →
    ∀ A u d x τ g h, M.Map A r₂.k Γ →
    ReadyReply e₁ νH r₂.k A r₂.s r₂.t u d x τ r₂.w g h →
    M.mem r₁.l r₁.n ∧ Loom.GStarPred M r₁.k r₂.k r₁.t r₂.t ∧
    M.app (M.app p₀.book.Inputs h₀) r₁.l = r₂.x ∧
    ∃ d' x' β args σ b g',
      M.atPair e₁.atoms.domain r₁.u d' ∧ Shorter e₁ r₁.k r₁.u d' x' ∧ M.mem δ β ∧
      Crossing e₁ r₂.w r₁.u (M.succ (M.succ r₂.k)) (M.succ (M.succ r₁.k))
        (triple M β) (M.succ β) args σ b g' ∧
      MovesAt a₁ β d' (M.succ r₁.k) g' ∧
      ∃ Catalog, Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
        (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g) ∧
      ∀ z, M.mem z δ → ∀ Z, ∃ α ρ T j f μ V P' f',
        ForwardStep e₁ Γ r₁.k r₁.s r₁.t A τ r₁.u d' z (provisions e₁ Catalog Z) α ρ T j f μ V P' f' ∧
        M.mem Z (M.app V μ) ∧ M.mem d' ρ ∧ M.mem x' (M.app W ρ) ∧ Entered e₁ f' d' r₁.k x' ∧
        Back e₁ f' Catalog Γ νH r₁.k r₁.s r₁.t A r₁.u d' x' ∧
        ∀ X y ξ w, Returned e₁ f' Catalog r₁.k r₁.s r₁.t X d' x' y ξ w → Reenter e₁ r₁ β g' d' x' ξ w

theorem alternate (pol : OrderedPolicy p₀ I₀ Γ) (up : Ascends p₀ I₀ Γ)
    (all : ∀ h r, Turn p₀ h r → M.mem (ready M h) I₀ → Everywhere e₁ r.u)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (wd : Woodin M δ) :
    Alternates p₀ I₀ Γ := by
  intro h₀ r₁ r₂ turn active nonzero cell A u d x τ g h am prev
  have tested := all _ _ turn active
  obtain ⟨ln,pred,inp,d',x',ud,cut,Catalog,root,mark,cat,rt,mt,go⟩ :=
    up _ _ _ turn active nonzero cell A u d x τ g h am prev
  obtain ⟨_,_,_,β,args,σ,b,g',db,cr,_⟩ :=
    OrderedPolicy.nonempty turn nonzero cell prev pol active
  have kw := turn.legal.2.1
  have action := tested β cr.nextLevel db _ _ _ ud (M.laws.infinity.1.2 _ kw)
    turn.legal.2.2.2.2.1 cr.hm cr.nextTruth
  refine ⟨ln,pred,inp,d',x',β,args,σ,b,g',ud,cut,db,cr,action,Catalog,cat,?_⟩
  intro z zd Z
  obtain ⟨α,ρ,T,j,f,μ,V,P',f',step,zx,dr,xr,ent,ans⟩ := go _ zd Z
  exact ⟨α,ρ,T,j,f,μ,V,P',f',step,zx,dr,xr,ent,ans.back step rt mt cf dt pol.seven kw,
    fun _ _ _ _ done => done.reenter cf dt wd pol.seven turn tested ud cut cr.nextLevel db cr.hm cr.nextTruth⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
