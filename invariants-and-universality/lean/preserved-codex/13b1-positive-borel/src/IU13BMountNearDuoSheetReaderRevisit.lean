import IU13BMountNearDuoSheetReaderTransferResume
import IU13BMountNearDuoSheetReaderAfterOld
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

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {N : M.obj} {r₃ : Loom.GStarRound M}
def LiftedWord (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog Table d u R μ V N h i : M.obj)
    (r₁ : Loom.GStarRound M) (H : M.obj) :=
  StageLevel p₀ I₀ E₀ d u R (M.app V μ) N h ∧ StageRoom M δ θ μ V N ∧
  PadData e₁ Γ νH Catalog Table (M.app V μ) ∧
  Entered e₁ h i (M.succ r₁.k) r₁.u ∧ (shiftedAtoms e₁ h).node r₁.u r₁.s r₁.t ∧
  Branch.Continues M M.empty M.omega (M.app h Tower) (M.app h a₁.sats) (M.app h e₁.lang)
    (M.app h e₁.payload) (M.app h Tree) (M.app h Γ) (M.app h νL) r₁.k r₁.s r₁.t H r₁.u

theorem revisit (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (ht : M.mem (triple M νL) (M.succ θ))
    (old : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (room : StageRoom M δ θ μ V X)
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ))
    (vm : M.Map H r₃.k (M.app f Γ))
    (node : M.mem (M.ordered (M.ordered r₃.s r₃.t) H) (M.app f Tree))
    (dt : M.mem d τ) (ans : Returned e₁ f Catalog r₃.k r₃.s r₃.t H z x y τ r₃.w)
    (now : Guarded p₀ I₀ E₀ E U T Z P F h₀ r₁ i)
    (issuer : LocalStage M P)
    (entry : SelectedEntry p₀ F P h₀ r₁ r₃ i τ)
    (high : AcrossCovers a₁ (M.succ (M.succ r₃.k)) c (Face.oneDown Branch.query))
    (cut : CommonCut M δ i X P τ β C B)
    (rd : M.mem ρ δ) (encl : Encloses M P M.omega ρ L) (lp : M.mem L P)
    (arrow : RelativeMap M C B Y j τ ρ L l t)
    (land : Landed M X P C Y j τ ρ (M.app F (M.app W δ)) l t L N g)
    (ac : M.mem A C) (col : Column M B c (M.app a₁.enc M.empty) (key a₁ r₁.k) (M.app e₁.payload r₃.w) A)
    (hit : M.mem r₁.u (M.app g A)) :
    ∃ h, (∀ a, M.mem a (M.app V μ) → M.app h a = M.app g (M.app f a)) ∧
      LiftedWord p₀ I₀ E₀ Γ Catalog Table d u R μ V N h i r₁ (M.app g H) := by
  have tx := old.cut.target
  have ax := tx _ cut.cp _ ac
  obtain ⟨h,next,space,comp,low⟩ := after_old old room issuer dt ans.small rd now.stage.small
    encl lp arrow land cut.bp cut.wb ax col hit
  have book := now.book
  obtain ⟨_,kw,tm,_,_,_,_,sm,_⟩ := now.move.legal
  obtain ⟨m,mark,mb⟩ := (e₁.auth _ _ _).mp book.node
  have ent := next.returns.toAlong.retain_rank book.below (M.laws.infinity.1.2 _ kw)
    book.original low book.key
  have st := old.kit.stock
  have hn := next.cut.node next.kit.under st.data.d11 st.power ent book.node
  refine ⟨h,comp,next,space,data,ent,hn,?_⟩
  have bit : (shiftedAtoms e₁ F).X = M.two := by
    change M.app F e₁.atoms.X = _
    rw [e₁.bx]
    exact (now.stage.cut.nat (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))).2
  rw [bit] at sm
  have law := image_resume delay stable entry.atIndex.arity ht kw sm tm mark high old data room
  have hx := (ordered_parts tx (tx _ (old.cut.arrow.1.2 _ st.tree).1 _ node)).2
  have px := (cell tx (old.cut.arrow.1.2 _ old.cut.pay).1 ans.entry.2.2.2).2
  have prev := law _ hx vm _ ans.entry.1 _ ans.small _ px ans.lower _ cut.bp cut.wb _ ax col
  exact transfer_resume old next land.arrow comp data.gx kw mark hx ax prev hit ent mb
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
