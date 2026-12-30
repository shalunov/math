import IU13BMountCurrentTyped
import IU13BMountCurrentSymbols
import IU13BMountCurrentDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

theorem Through.packed (b : Through M Γ S p t f) (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M δ Γ) (stock : Tree M Clock T δ Γ S)
    (read : Read M Clock p l r) : PackedGameBranch M δ T l r := by
  obtain ⟨z,a,x,g,zr,ar,xr,gm,sp⟩ := decode abc b.2.2.1
  refine ⟨z,a,x,g,zr,ar,xr,gm,?_⟩
  intro n nw
  have mw := (clk.1.2 _ nw).1
  have fit : ∃ k, M.mem k M.omega ∧ M.sub n k ∧ M.sub (M.app Clock n) k := by
    rcases M.omega_ord.2.2 _ _ nw mw with h|h|h
    · exact ⟨_,nw,fun _ a => a,h ▸ fun _ a => a⟩
    · exact ⟨_,mw,fun _ a => M.omega_ord.2.1 _ mw _ h _ a,fun _ a => a⟩
    exact ⟨_,nw,fun _ a => a,fun _ a => M.omega_ord.2.1 _ nw _ h _ a⟩
  obtain ⟨k,kw,nk,mk⟩ := fit
  obtain ⟨s,b',u,sm,ss,_,_,_,uf,hit⟩ := b.2.2.2 _ kw
  obtain ⟨j,_,sj,_,_,w⟩ := stock.read.mp hit
  have kj : M.sub k j := fun _ h => (pair_domain sj (sm.2 _ h).2).1
  obtain ⟨v,l',r',z',a',x',g',vt,e,ll,rr,zz,aa,xx,gg,vis,digits⟩ :=
    w _ _ nw (fun _ h => kj _ (nk _ h)) (clk.1.2 _ nw).2 (fun _ h => kj _ (mk _ h))
  obtain ⟨lb,rb⟩ := vis.bits clk read ss sm nw mk ll rr
  obtain ⟨zb,ab,xb,gs⟩ := sp.recover nw zz aa xx gg (by
    intro i hi
    obtain ⟨w,h,d⟩ := digits _ hi
    exact ⟨_,uf _ h,d⟩)
  rw [Rule5.HistoryMark.packed_fields_iff.mp e] at vt
  exact ⟨_,_,_,_,_,_,lb,rb,zb,ab,xb,gs,vt⟩
end Current
end Arena
end IU13B1.Neeman
