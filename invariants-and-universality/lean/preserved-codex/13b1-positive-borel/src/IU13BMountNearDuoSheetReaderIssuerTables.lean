import IU13BMountNearDuoSheetReaderIssuerRow
import IU13BMountNearDuoSheetReaderRegions
import IU13BMountNearDuoSheetReaderGroundShelter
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
def IssuerTables (M : ZFCModel.{0}) (X P C j d ρ K : M.obj) :=
  ∃ I J D A E F H, M.Product d d I ∧ M.Product ρ ρ J ∧ M.Product I d D ∧ M.Product J ρ A ∧
    M.mem d C ∧ M.mem I C ∧ M.mem D C ∧ M.mem ρ K ∧ M.mem J K ∧ M.mem A K ∧
    M.mem E K ∧ M.mem F K ∧ M.mem H K ∧
    IssuerRow M X P C j d ρ E ∧ IssuerRow M X P C j I J F ∧ IssuerRow M X P C j D A H

theorem issuer_tables (tx : M.isTrans X) (tP : M.isTrans P)
    (cx : M.mem C X) (cp : M.mem C P) (cover : Shelters M X β C)
    (db : M.mem d β) (ck : M.mem C K) (rk : M.mem ρ K)
    (yp : M.mem Y P) (jp : M.mem j P) (jm : M.Map j C Y)
    (sub : M.sub C K) (law : SectionTables M P K) (sq : Squares M K) :
    IssuerTables M X P C j d ρ K := by
  have dc := cover.2.1 _ db
  obtain ⟨I,ic,ii⟩ := cover.2.2.1.products dc dc
  obtain ⟨D,dd,di⟩ := cover.2.2.1.products ic dc
  obtain ⟨J,jk,ji⟩ := sq.products rk rk
  obtain ⟨A,ak,ai⟩ := sq.products jk rk
  have make := law _ ck _ yp _ jp jm
  obtain ⟨E,ek,e⟩ := make _ (sub _ dc) _ rk
  obtain ⟨F,fk,f⟩ := make _ (sub _ ic) _ jk
  obtain ⟨H,hk,h⟩ := make _ (sub _ dd) _ ak
  exact ⟨I,J,D,A,E,F,H,ii,ji,di,ai,dc,ic,dd,rk,jk,ak,ek,fk,hk,
    issuer_row tx cx cover dc (section_read tP cp jm e),
    issuer_row tx cx cover ic (section_read tP cp jm f),
    issuer_row tx cx cover dd (section_read tP cp jm h)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
