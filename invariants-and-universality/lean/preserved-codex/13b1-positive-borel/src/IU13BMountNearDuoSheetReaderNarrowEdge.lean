import IU13BMountNearDuoSheetReaderCutAgreement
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
variable {Q Q' H' b' N : M.obj}
variable (cutX : RegularCut M X b H Q) (cutP : RegularCut M P b' H' Q')
variable (db : M.mem δ b) (db' : M.mem δ b')
variable (issued : Issuance M δ X P K N g τ η)

def Narrowed (M : ZFCModel.{0}) (Q Q' W H H' τ η k : M.obj) :=
  ∃ ρ B l t E F S D T R G,
    M.mem τ η ∧ M.mem η ρ ∧ M.sub ρ (M.app k τ) ∧
    M.mem B Q ∧ M.mem B Q' ∧ M.sub τ B ∧ M.isTrans B ∧
    M.atPair H τ B ∧ M.atPair H' τ B ∧
    AgreeOn M Q' Q τ B ∧ SourceTables M Q' τ ρ E F S D l t ∧
    Plane M Q τ ρ E F S T R W G ∧ Constants M Q τ G M.omega W k

include cutX cutP db db' issued in
theorem Issuance.narrow (od : M.Ordinal δ) (wide : Wider M X δ b)
    (sx : Sheltered M X δ) (sp : Sheltered M P δ) (loc : Local M P)
    (kp : M.mem K Q') (e : Elementary M Q (M.app g Q) k)
    (same : ∀ y, M.mem y Q → M.app k y = M.app g y) :
    Narrowed M Q Q' (M.app g Q) H H' τ η k := by
  obtain ⟨tm,ρ,β,C,B,Y,j,l,t,L,mr,m,rel,land⟩ := issued
  obtain ⟨I,J,D,A,E,F,S,S',T,R,G,ek,fk,sk,sk',_,_,tab,_,plane,co⟩ := land.records
  have cut := m.2.2.2.2.1.2.2.2.2
  have td := od.1 _ m.2.1 _ rel.above
  have tk := cutX.hist.ord.1 _ db _ td
  have w := cutX.hist.ord.1 _ tk _ m.1
  have tk' := cutP.hist.ord.1 _ db' _ td
  have w' := cutP.hist.ord.1 _ tk' _ m.1
  have wr := (ord_mem od m.2.1).1 _ rel.above _ m.1
  obtain ⟨bq,bq',tr,sb,z,z'⟩ := common_graphs cutX cutP db db' cut sx sp
  obtain ⟨_,_,_,_,_,a,b'⟩ := common_base cut cutX cutP db db'
  have low := cutP.relative_local loc w'
  have sub := low.trans _ kp
  have t₀ := table_below cutP loc w' tk' (cutP.hist.ord.1 _ db' _ m.2.1) tab
    (sub _ ek) (sub _ fk) (sub _ sk) (sub _ sk')
  have trQ := cutX.hist.transitive (at_top _ _) cutX.top
  obtain ⟨U,R',G',low',car,agree⟩ := Wider.carrier plane co wr wide cutX w tk
    (land.arrow.map_trans land.trans cutX.inner trQ)
  have p₀ := t₀.plane car (cutX.relative_local plane.loc w)
    (cutX.hist.bounds cutX.top cutX.lim) (cutX.ordinals _ tk) low z' (fun _ t => t)
  refine ⟨ρ,B,l,t,E,F,S,S',U,R',G',tm,mr,?_,bq,bq',sb,tr,a,b',z,t₀,p₀,
    Wider.constants plane co wr wide cutX w tk low' car agree e.1 same⟩
  rw [same _ (cutX.ordinals _ tk)]
  exact land.jump

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


