import IU13BMountNearDuoSheetReaderInsideRegister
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
def PairRanks (M : ZFCModel.{0}) (δ d X P L ρ β A B : M.obj) :=
  M.mem d β ∧ M.mem β ρ ∧ M.mem β δ ∧ RankInaccessibleAt M X β ∧ RankInaccessibleAt M P β ∧
  M.mem A L ∧ M.mem A X ∧ M.mem A P ∧ WideRank M X β A ∧ WideRank M P β A ∧
  M.mem B L ∧ M.mem B X ∧ M.mem B P ∧ WideRank M X d B ∧ WideRank M P d B

theorem pair_ranks (path : Along e₁ τ w R (M.app V μ) P f L)
    (br : Derived.Bridge M z F Y j τ ρ L l t) (cm : M.Cofinality μ μ) (v : levels M μ V)
    (rd : M.mem ρ δ) (zm : M.mem z μ) (jump : M.sub ρ (M.app f τ))
    (test : Reads M z F j L f) (rec₀ : Records M z F τ H C)
    (a : Overlap M X δ H C j L ρ d) (visible : RegistersInside M X ρ j C) :
    ∃ β A B, PairRanks M δ d X P L ρ β A B := by
  obtain ⟨h,c,_,⟨ta,ha,ca⟩,_⟩ := rec₀
  obtain ⟨β,bd,db,br₀,A,ax,B,bx,ra,rb,p,pl,q,ql,rfl,rfl,G,_,I,ix,jg,ji,bi,pg,qg⟩ := a
  have ins := v.mono cm.1.1 (at_top _ _) zm
  rw [v.agree br.levels cm.1.1 (below_top zm) (at_top _ _)] at ins
  have base := register_on_rank br.cut br.levels br.small h c cm.1.1 v (below_top zm)
  have m₀ := path.step
  have law := lift_register m₀.arrow m₀.source m₀.target (ins _ ta) (ins _ ha) (ins _ ca) base
  have bl := br.region _ br₀
  have ap := path.covered _ (ordered_parts br.closure pl).2
  have bp := path.covered _ (ordered_parts br.closure ql).2
  rw [←map_at br.elem.1 jg] at pg qg
  have xi := visible _ ix ji _ br₀ bi
  rw [←map_at br.elem.1 ji] at bi
  have t₀ := law _ (jump _ br₀)
  have t₁ := law _ (jump _ ((ord_mem a₁.inc.1.1 rd).1 _ br₀ _ db))
  exact ⟨β,A,B,db,br₀,bd,xi,t₀.1.mp ((test _ ca _ bl).mpr bi),
    (ordered_parts br.closure pl).2,ax,ap,ra,(t₀.2 _ ap).mp ((test _ ha _ pl).mpr pg),
    (ordered_parts br.closure ql).2,bx,bp,rb,(t₁.2 _ bp).mp ((test _ ha _ ql).mpr qg)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
