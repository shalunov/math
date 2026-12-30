import IU13BMountNearDuoSheetReaderOddPower
import IU13BMountNearDuoSheetReaderImageViews
import IU13BMountNearDuoSheetReaderPairedLocal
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
def BookTables (M : ZFCModel.{0}) (X P C Y j d ρ K l t : M.obj) :=
  ∃ I J D A E F H S, M.mem E K ∧ M.mem F K ∧ M.mem H K ∧ M.mem S K ∧
    Derived.LocalKit M P C Y j d ρ I J D A E F H ∧
    LayerRead M C j ρ S ∧ SourceTables M P d ρ E F H S l t ∧ AgreeOn M P X d d

theorem book_tables (tp : FiniteCore M P) (kp : M.sub K P)
    (cp : M.mem C P) (ck : M.mem C K) (cover : Shelters M P β C)
    (core : Local M C) (bound : Bounds M C) (closed : HasLists M C C)
    (small : M.Ordinal d) (big : M.Ordinal ρ) (wd : M.mem M.omega d)
    (yp : M.mem Y P) (jp : M.mem j P) (lc : M.mem l C) (tc : M.mem t C)
    (arrow : RelativeMap M C B Y j d ρ L l t)
    (tab : IssuerTables M X P C j d ρ K) (views : LayerViews M P M.omega K) :
    BookTables M X P C Y j d ρ K l t := by
  obtain ⟨I,J,D,A,E,F,H,sq,sq',tri,tri',dc,ic,gc,rk,_,_,ek,fk,hk,u,b,h⟩ := tab
  have kit : Derived.LocalKit M P C Y j d ρ I J D A E F H :=
    ⟨core,arrow.elem,arrow.trans,dc,ic,gc,small.1,big.1,arrow.jump,sq,sq',tri,tri',
      u.toSliceTable,b.toSliceTable,h.toSliceTable⟩
  obtain ⟨S,sk,sv⟩ := views _ ck _ yp _ jp arrow.elem.1 _ rk
  have bk := layer_read tp (kp _ sk) (kp _ rk) arrow.elem.1 sv
  have sub := tp.trans _ cp
  have fix := fun i iw => arrow.fixed i (small.1 _ wd _ iw)
  exact ⟨I,J,D,A,E,F,H,S,ek,fk,hk,sk,kit,bk,
    ⟨sub _ dc,kp _ rk,kp _ ek,kp _ fk,kp _ hk,kp _ sk,
      ⟨u.odd_power sub cover dc,I,J,sq,sq',b.odd_power sub cover ic⟩,
      kit.digits sub lc tc arrow.digits,kit.boolean,kit.normal,kit.cylinders fix bk,
      kit.complete fix bk bound closed arrow.lists sub⟩,b.even_agree sub cover ic sq⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
