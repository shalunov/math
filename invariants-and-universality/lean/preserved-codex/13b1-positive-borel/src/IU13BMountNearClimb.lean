import IU13BMountNearAnswers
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

def Climb (e₁ : Equipped a₁ Tree Subtype High Cap) (Γ νH k s t A τ u d x : M.obj) :=
  ∃ Catalog root mark,
    Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g) ∧
    M.atPair a₁.marks (M.ordered M.empty M.empty) root ∧ M.atPair a₁.marks (M.ordered s t) mark ∧
    ∀ z, M.mem z δ → ∀ Z, ∃ α ρ T j f μ V P' f',
      ForwardStep e₁ Γ k s t A τ u d z (provisions e₁ Catalog Z) α ρ T j f μ V P' f' ∧
      M.mem Z (M.app V μ) ∧ M.mem d ρ ∧ M.mem x (M.app W ρ) ∧ Entered e₁ f' d k x ∧
      CofinalAnswers e₁ f' Catalog Γ νH k s t A u d x root mark

theorem climb
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (wood : Woodin M δ) (seven : RuleSeven e₁)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega) (node : e₁.atoms.node u s t)
    (cut : Shorter e₁ k u d x) (start : CanShift e₁ Γ k s t A τ u d) :
    Climb e₁ Γ νH k s t A τ u d x := by
  have lt := (ordinal_le a₁.ord ht).1 _ (below_top gap) _ (at_top _ _)
  have bt := below_top (below_le a₁.ord ht lt)
  obtain ⟨Catalog,cat⟩ := a₁.move_graph bt (below_top (below_top a₁.high))
  have rt := (a₁.reg.read M.laws.infinity.1.1 (Calculus.empty_map M M.two) (Calculus.empty_map M M.omega)).1
  have mt := (a₁.reg.read kw sm tm).1
  refine ⟨Catalog,_,_,cat,rt,mt,?_⟩
  intro z zd Z
  have dd := (pair_domain e₁.dm cut.2.1).2
  obtain ⟨r,rd,_,zr,_,dr,xr⟩ := cover_inputs (e := e₁) wood dd cut.2.1 zd
  obtain ⟨α,ρ,T,j,f,μ,V,P',f',step⟩ := start r rd (provisions e₁ Catalog Z)
  have env := step.held
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  have below := reg.reg.1.1.1 _ step.high
  have xp := reg.lev.mono reg.inc.1.1 (below_top reg.small) step.high _ xr
  have xe := env.holds reg cf (reg.enter cf (below _ dr) kw cut.1 xp cut.2.2.2.1)
  have twins := step.twin cf dt agree present kw ht node
  obtain ⟨zx,law⟩ := image_permits env reg cf wood seven gap ht tree empty kw sm tm rt mt cat
  obtain ⟨dx,_,sx,dom,_⟩ := reg.tables e₁ cf
  have dm := image_map env.arrow (env.lev.trans env.cf.1.1 (at_top _ _)) env.trans
    (env.includes _ sx) (env.includes _ dx) (env.includes _ dom) e₁.dm
  have ans := law.answers twins step.enters xe (pair_domain dm xe.2.1).2 cut
  exact ⟨α,ρ,T,j,f,μ,V,P',f',{step with high := below _ zr},zx,below _ dr,xp,xe,ans⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
