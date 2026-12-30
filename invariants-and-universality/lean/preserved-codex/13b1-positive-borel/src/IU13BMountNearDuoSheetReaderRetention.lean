import IU13BMountNearDuoSheetReaderFirstPair
import IU13BMountNearDuoSheetReaderCapacityUp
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
variable {π H' γ N Q Q' α' D' : M.obj}

def Abundant (M : ZFCModel.{0}) (Y γ : M.obj) :=
  ∀ u, M.mem u γ → M.mem M.omega u → ∃ a, M.mem a γ ∧ Grade M Y M.omega u a

def Retention (M : ZFCModel.{0}) (δ Z Y H τ π σ : M.obj) :=
  Throughout M Z Y π σ ∨
  ∃ γ D, M.mem τ γ ∧ M.mem γ δ ∧ M.atPair H γ D ∧ Abundant M Y γ ∧ Throughout M Z D π σ

structure Preservation (M : ZFCModel.{0}) (δ Y H A J ρ L σ s : M.obj) : Prop where
  below : M.mem ρ δ
  left : Window M Y H ρ L
  right : Window M A J ρ L
  supply : Abundant M A ρ
  carry : ∀ x, M.mem x L → M.app s x = M.app σ x

theorem Preservation.retained (p : Preservation M δ Y H A J ρ L σ s)
    (od : M.Ordinal δ) (hist : History M P b H) (db : M.mem δ b)
    (l : Local M A) (tr : M.mem τ ρ) (prev : Retention M δ Z Y H τ π σ) :
    Retention M δ Z A J τ π s := by
  obtain ⟨wr,_,_,I,old,i⟩ := p.left
  obtain ⟨_,_,hit,K,new,k'⟩ := p.right
  have all : Throughout M Z L π σ → Retention M δ Z A J τ π s := by
    intro prior
    exact .inr ⟨ρ,L,tr,p.below,hit,p.supply,fun x xz xl => (prior _ xz xl).trans (p.carry _ xl).symm⟩
  rcases prev with full|⟨γ,D,tg,gd,atD,fresh,prior⟩
  · exact all (fun x xz xl => full _ xz (old.hist.trans _ old.inner _ xl))
  rcases ord_compare (ord_mem od gd) old.hist.ord with sub | gr
  · have lh := p.left.2.2.1
    have inc : M.sub L D := by
      have gb := hist.ord.1 _ db _ gd
      rcases ord_compare old.hist.ord (ord_mem od gd) with rev | rg
      · have eq := M.laws.ext _ _ (fun x => ⟨sub x,rev x⟩)
        rw [eq] at lh
        rw [hist.unique (below_top gb) lh atD]
        exact fun _ a => a
      exact (hist.below (below_top gb) atD rg lh).2
    exact all (fun x xz xl => prior x xz (inc _ xl))
  have di := (i _ (below_top gr) D).mpr atD
  have dj := (k' _ (below_top gr) D).mp (same_level old new gr di)
  refine .inr ⟨γ,D,tg,gd,dj,?_,?_⟩
  · intro u ug wu
    obtain ⟨a,ag,grade⟩ := fresh u ug wu
    exact ⟨a,ag,grade_across old new l wr (old.hist.ord.1 _ gr _ ag) grade⟩
  intro x xz xd
  exact (prior _ xz xd).trans (p.carry _ ((old.hist.below (at_top _ _) old.top gr di).2 _ xd)).symm

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
