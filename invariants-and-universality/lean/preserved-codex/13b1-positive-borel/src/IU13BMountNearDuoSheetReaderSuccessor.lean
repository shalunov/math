import IU13BMountNearDuoSheetReaderRoundTwo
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
variable {r₂ : Loom.GStarRound M}
variable {μ₀ V₀ f₀ d₀ u₀ R₀ : M.obj}
def Successor (p₀ : Policy e₁ Clock νH) (μ₀ V₀ f₀ d₀ u₀ R₀ : M.obj) (I₀ E₀ Γ A P₁ h₀ b₀ : M.obj)
    (r₂ : Loom.GStarRound M) (i τ w z b : M.obj) :=
  ∃ F ρ L Y j l t R, levels M z F ∧ M.mem z ρ ∧ M.mem ρ δ ∧
    M.mem L P₁ ∧ M.mem Y P₁ ∧ M.mem j P₁ ∧ M.mem R (M.app F z) ∧
    M.mem r₂.u L ∧ M.mem r₂.u (M.app j R) ∧ Derived.Bridge M z F Y j τ ρ L l t ∧
    Column M (M.app W τ) b (M.app a₁.enc M.empty) (key a₁ r₂.k) (M.app e₁.payload w) R ∧
    Encloses M P₁ M.omega ρ L ∧ HasLists M L L ∧
    (∀ H C, Records M z F τ H C → Overlap M P₁ δ H C j L ρ i ∧ RegistersInside M P₁ ρ j C) ∧
    ∃ Catalog, Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g) ∧
      ∃ Table, Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table
        (fun d q g => MovesAt a₁ νH d q g) ∧
        ∃ p, AcrossRanks a₁ (M.succ r₂.k) p Witness.query ∧
          ∀ U, ∃ μ V P f,
            Expanded p₀ I₀ E₀ Γ A τ w R r₂.u L ρ l t (provisions e₁ Catalog
              (M.ordered νH (M.ordered (triple M νL) (extra M νH Table U)))) μ V P f ∧
            M.mem U (M.app V μ) ∧ Returns e₁ τ w R (M.app V μ) P f L ∧
            Reads M z F j L f ∧ Common M δ i P₁ P ∧
            Entered e₁ f i (M.succ r₂.k) r₂.u ∧
            (shiftedAtoms e₁ f).node r₂.u r₂.s r₂.t ∧
            ∃ x, Shorter e₁ r₂.k r₂.u i x ∧ Entered e₁ f i r₂.k x ∧
              ∃ β C B, PairRanks M δ i P₁ P L ρ β C B ∧
            ∃ X, M.Map X r₂.k (M.app f Γ) ∧ M.sub (M.app f A) X ∧
              M.mem (M.ordered (M.ordered r₂.s r₂.t) X) (M.app f Tree) ∧
              Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
                (M.app f e₁.payload) (M.app f Tree) r₂.k X r₂.u (M.app f νL) ∧
              Live M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
                (M.app f e₁.payload) (M.app f Tree) r₂.k X r₂.u (M.app f νH) ∧
              LowerRecord M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
                (M.app f e₁.payload) (M.app f Table) (M.app f Tree) r₂.k X (M.app f νH)
                (M.succ (M.app f νH)) x i (M.app e₁.payload x) (M.succ r₂.k) ∧
              ∀ y, M.mem y δ → ∃ ξ w, Returned e₁ f Catalog r₂.k r₂.s r₂.t X i x y ξ w ∧
                RoundTwo p₀ μ₀ V₀ f₀ d₀ u₀ R₀ I₀ E₀ h₀ b₀ r₂ P₁ P f C B β i w ξ x p

theorem successor (m₀ : AtCut e₁ d₀ u₀ R₀ (M.app V₀ μ₀) P' f₀)
    (o : Supplies p₀ I₀ E₀ (M.app V₀ μ₀)) (pref : Preferred p₀ I₀ E₀)
    (rows : PolicyRows p₀ (M.app V₀ μ₀)) (lm : M.mem p₀.labels (M.app V₀ μ₀))
    (now : ImageTurn p₀ I₀ E₀ f₀ h₀ r₂) (book : Booked e₁ f₀ r₂ i)
    (n : r₂.n = M.one) (first : M.app (M.app (M.app f₀ p₀.book.Inputs) h₀) M.empty = b₀)
    (init : LegalChoice p₀ μ₀ V₀ f₀ d₀ u₀ R₀ I₀ E₀ Γ A P' r₂ i τ w z b) :
    Successor p₀ μ₀ V₀ f₀ d₀ u₀ R₀ I₀ E₀ Γ A P' h₀ b₀ r₂ i τ w z b := by
  obtain ⟨F,ρ,L,Y,j,l,t,R,lev,zr,rd,lp,yp,jp,rx,ul,memb,br,col,encl,closed,shares,Catalog,cat,
    Table,tbl,p,full,supply⟩ := init
  refine ⟨F,ρ,L,Y,j,l,t,R,lev,zr,rd,lp,yp,jp,rx,ul,memb,br,col,encl,closed,shares,Catalog,cat,
    Table,tbl,p,full,?_⟩
  intro U
  obtain ⟨μ,V,P,f,ext,um,path,read,comm,entry,node,x,cut,xe,β,C,B,ranks,X,vm,sub,leaf,lo,hi,record,go⟩ := supply U
  refine ⟨μ,V,P,f,ext,um,path,read,comm,entry,node,x,cut,xe,β,C,B,ranks,X,vm,sub,leaf,lo,hi,record,?_⟩
  intro y yd
  obtain ⟨ξ,v,ans,prev⟩ := go _ yd
  exact ⟨ξ,v,ans,round_two m₀ o pref rows lm now book n first prev⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
