import IU13BMountNearDuoSheetReaderBackedRow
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
variable {D₁ D₂ Picker Out Q N row : M.obj}
variable {X₂ A₂ B₂ f₂ : M.obj} (fold : Counted M X₂ A₂ B₂ f₂)
variable (desk : Desk M δ L A D₁ D₂ Picker) (keep : M.mem Picker A₂)

variable {Q' H' : M.obj}
def IndexedRow (M : ZFCModel.{0}) (Q Q' W H H' τ η k ρ B : M.obj) :=
  ∃ l t E F S D T R G,
    M.mem τ η ∧ M.mem η ρ ∧ M.sub ρ (M.app k τ) ∧
    M.mem B Q ∧ M.mem B Q' ∧ M.sub τ B ∧ M.isTrans B ∧
    M.atPair H τ B ∧ M.atPair H' τ B ∧
    AgreeOn M Q' Q τ B ∧ SourceTables M Q' τ ρ E F S D l t ∧
    Plane M Q τ ρ E F S T R W G ∧ Constants M Q τ G M.omega W k


include fold in
theorem BoundRow.indexed
    (loc : Local M D₂) (pa : M.mem D₂ A₂)
    (qa : UnderRank M A₂ D₂ Q) (ia : UnderRank M A₂ D₂ Q')
    (ya : UnderRank M A₂ D₂ W) (ta' : UnderRank M A₂ D₂ τ)
    (ma : M.mem η A₂) (ha : M.mem H A₂) (ha' : M.mem H' A₂)
    (ra : UnderRank M A₂ D₂ (M.ordered (M.ordered u B) ρ))
    (tq : M.isTrans Q') (ix : Local M (M.app f₂ Q')) (px : Local M (M.app f₂ Q))
    (bx : Bounds M (M.app f₂ Q))
    (bnd : BoundRow M Q Q' W H H' τ η k (M.ordered (M.ordered u B) ρ)) :
    M.mem k A₂ ∧ M.Map k Q W ∧
    M.mem ρ A₂ ∧ M.mem B A₂ ∧ IndexedRow M (M.app f₂ Q) (M.app f₂ Q') (M.app f₂ W) (M.app f₂ H) (M.app f₂ H')
      (M.app f₂ τ) (M.app f₂ η) (M.app f₂ k) (M.app f₂ ρ) (M.app f₂ B) := by
  obtain ⟨ρ',B',l,t,E,F,S,D,T,R,G,eq,tm,mr,jump,bq,bq',sb,tr,a,a',z,tab,plane,co⟩ := bnd
  obtain ⟨eq',rfl⟩ := ordered_inj (M := M) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq'
  obtain ⟨u1,ρa⟩ := fold.split_rank loc.trans ra
  obtain ⟨u2,Ba⟩ := fold.split_rank loc.trans u1
  obtain ⟨u3,la⟩ := fold.split_rank loc.trans u2
  obtain ⟨u4,ta⟩ := fold.split_rank loc.trans u3
  obtain ⟨u5,Ea⟩ := fold.split_rank loc.trans u4
  obtain ⟨u6,Fa⟩ := fold.split_rank loc.trans u5
  obtain ⟨u7,Sa⟩ := fold.split_rank loc.trans u6
  obtain ⟨u8,Da⟩ := fold.split_rank loc.trans u7
  obtain ⟨u9,Ta⟩ := fold.split_rank loc.trans u8
  obtain ⟨ka,Ga⟩ := fold.split_rank loc.trans u9
  have wp : UnderRank M A₂ D₂ M.omega := ⟨fold.cut.hull.nat,loc.nat⟩
  obtain ⟨z',s',⟨R',p⟩,c⟩ :=
    Counted.copy_row fold pa Sa.1 Da.1 la.1 ta.1 loc qa ta' ρa Ea Fa Ta Ga ya wp ka ia Ba
      ix px bx z sb tq tab plane co
  refine ⟨ka.1,co.map,ρa.1,Ba.1,_,_,_,_,_,_,_,R',_,(fold.mem ta'.1 ma).mpr tm,
    (fold.mem ma ρa.1).mpr mr,?_,(fold.mem Ba.1 qa.1).mpr bq,(fold.mem Ba.1 ia.1).mpr bq',
    fold.sub Ba.1 ta'.1 sb,fold.section_trans Ba.1 tr,
    (fold.cut.graph_entry ha ta'.1 Ba.1).mpr a,(fold.cut.graph_entry ha' ta'.1 Ba.1).mpr a',
    z',s',p,c⟩
  rw [fold.eval ka.1 qa.1 ya.1 co.map ta'.1 plane.crit]
  exact fold.sub (fold.value ka.1 ta'.1 co.map plane.crit) ρa.1 jump

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


