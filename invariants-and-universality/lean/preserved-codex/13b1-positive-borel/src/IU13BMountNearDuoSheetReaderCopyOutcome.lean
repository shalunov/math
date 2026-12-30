import IU13BMountNearDuoSheetReaderDownstream
import IU13BMountBankSuccessor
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
variable {N Q Q' N₀ α₀ π H' e₀ : M.obj}

def CopyOutcome (M : ZFCModel.{0}) (N α A X Q Z π σ i ρ L : M.obj) :=
  ∃ P j j₀ X' s, Elementary M N P j ∧ Elementary M Q P j₀ ∧
    (∀ b, M.mem b Z → M.app j (M.app i b) = M.app j₀ (M.app π b)) ∧
    Bank.Prepared M N α A X' s ∧ M.mem X' X ∧ M.mem s X' ∧
    M.app s ρ = M.app σ ρ ∧ (∀ x, M.mem x L → M.app s x = M.app σ x)

theorem Workshop.advance (w : Workshop M Z Y F H τ ρ δ β C L)
    (row : IndexedRow M Z Y N F H τ η k ρ B)
    (ultra : Elementary M Z N k)
    (src : RegularCut M N α U A) (sn : M.mem (M.succ α) N)
    (drop : M.mem ρ α) (low : M.atPair U ρ L) (cap : Capacity.Limit M N ρ)
    (pre : Bank.Prepared M N₀ α₀ Z Q π) (domain : NoCofinalMap M N₀ τ α₀)
    (x : Stocked M X) (issuer : Elementary M Y X σ) (sx : M.mem σ X)
    (me : M.Map e₀ M.omega A) (onto : M.Onto e₀ M.omega A)
    (common : SameImages M π σ β C) :
    CopyOutcome M N α A X Q Z π σ k ρ L := by
  obtain ⟨l,r,E,F',S,T,T₀,R,G₀,_,_,_,_,_,_,_,_,_,_,ts,plane,cs⟩ := row
  obtain ⟨θ,D,I,J,kt,_,dc,kl,lo,mid,sz,st,ag⟩ := w.inner
  obtain ⟨K,⟨wd,sd,_,V,room,_⟩,_,small⟩ := w.room
  obtain ⟨wt,tb,_,l₀,r₀,wr,sy,_,H',old,_⟩ := w.actual
  have tc := lo.hist.trans _ lo.inner _ kl
  have tC := l₀.2.2.2.choose_spec.1.hist.transitive (at_top _ _) l₀.2.2.2.choose_spec.1.top
  have cτ := tC _ dc _ kl
  have pred := pre.arrow
  have q := pre.stock
  have wy := old.hist.trans _ ts.supp _ wr
  have y := x.toLocal.down issuer old.hist.trans wy
  have tr := lo.hist.transitive (at_top _ _) lo.top
  have tw := lo.hist.ord.1 _ kt _ wt
  have d : Transfer M Y X Z Q π σ τ ρ E F' θ J D :=
    ⟨plane.loc,y,q.toLocal,x.toLocal,plane.bounds,pred,issuer,mid,tw,
      lo.hist.trans _ lo.inner,kl,ts.supp,ts.unary,ts.binary,fun _ m => common.2.2 _ (tC _ dc _ m)⟩
  obtain ⟨same,agree⟩ := images_of_window l₀ r₀ q x pred issuer common cτ dc
  have sel := pre.choose τ tc domain
  have sel₀ := Bank.select_down plane.loc q.toLocal pred tc sel
  rw [common.2.2 _ cτ] at sel
  obtain ⟨_,_,_,_,P,G,_,m,go⟩ := shifted_step ts plane.toCarrier q x pred plane.loc.trans
    plane.loc.nat issuer old wr mid tw st kl lo sz kt (common.2.2 _ dc) (common.2.2 _ cτ)
    ag same cs.values room wd sd (small _ dc (tr _ kl) _ ts.unary)
    sx sy ultra src sn drop low me onto cap agree
  obtain ⟨j,jm⟩ := d.on_terms plane m
  have lp := m.plane q (common.2.2 _ cτ ▸ (pred.1.2 _ tc).1)
  have dec := ts.coordinates.agrees ag (tr _ kl)
  have el := d.elementary_shift lo ts.domains plane dec lp m.codes wr sel₀ sel jm
  have ar := (issuer.mem_iff wy ts.supp).mpr wr
  obtain ⟨j₀,co'⟩ := lp.constants ar
  have el' := Los.elementary lp m.codes sel ar co'
  obtain ⟨anch,_,_,_,_,_,_,_,_,fit,_,_,X',_,s,nt,inX,_⟩ := go j el jm.read
  have later := Bank.later src (src.hist.ord.1 _ drop _ wr) sn el anch.closed.toLocal nt fit
  exact ⟨P,j,j₀,X',s,el,el',d.constant_square m q jm wr cs co',later,inX,nt.internal,nt.point,nt.common⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


