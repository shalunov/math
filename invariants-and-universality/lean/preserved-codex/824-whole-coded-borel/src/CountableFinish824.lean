import FullName824
import RelativeGames824
import LowerClause824
import Small824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
open IU11121.Forcing
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)

universe u
open UnionCode IU11121.Extension
include h z in
theorem model_ideal [Countable V.obj] (wo : ∀ X, ∃ L, wellOrder V.toSets X L) :
    idealClause V.toSets := by
  intro p cp i v
  obtain ⟨q,cq,c⟩ := intersection h cp
  obtain ⟨_,_,_,_,_,C,Q,D,S,W,E,a,b,T,f,cl,_,_,_,w,_,t,_,_,m,k,_⟩ :=
    probability_board (same h) z wo cq c i v
  exact k (maximal_name_full h z wo cl cq w t m.1)

theorem zfc_ideal {M : Sets.{0}} [Countable M.obj] (m : ZF M) (a : choice M)
    (wo : ∀ X, ∃ L, wellOrder M X L) : idealClause M := by
  obtain ⟨o,u,k,c⟩ := expand_zf m a
  let Z : ZFCModel := ⟨expand M o u k,c⟩
  let _ : Countable Z.obj := (inferInstance : Countable M.obj)
  exact model_ideal (V:=Z) (zf_of_zfc c) c.choice wo

theorem countable_ideal {M : Sets.{0}} [Countable M.obj] (m : ZF M) : idealClause M := by
  intro p cp i v
  obtain ⟨D,j,a,q,t,ca,_,_,l,_,_,b,out,_⟩ := relative_games m cp i v
  let _ : Countable D.obj := Function.Injective.countable (f:=j.i) fun _ _ e => j.inj e
  refine out (zfc_ideal j.inside t.2 (inner_orders l j.inside) a ca b.2.2.2.1 ?_)
  intro r rr
  obtain ⟨x,rx,u⟩ := b.2.2.2.2.1 _ rr
  exact ⟨x,rx,fun _ y e => (u _ y e).2.2⟩

theorem zf_ideal {M : Sets.{u}} (m : ZF M) : idealClause M := by
  obtain ⟨N,k,c,e,t,w,a,b,d⟩ := small_zf m
  let _ : Countable N.obj := c
  exact ideal_elementary m k e t w a b d (countable_ideal k)

end Brief824.Degree
