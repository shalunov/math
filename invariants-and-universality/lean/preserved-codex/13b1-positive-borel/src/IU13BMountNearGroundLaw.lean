import IU13BMountNearChannel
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

variable {Catalog root mark : M.obj}

theorem ground_permits
    (wood : Woodin M δ) (seven : RuleSeven e)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (rt : M.atPair a₀.marks (M.ordered M.empty M.empty) root)
    (mt : M.atPair a₀.marks (M.ordered s t) mark)
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₀ (M.succ (M.succ νL)) d q g)) :
    Permits M M.empty M.omega Tower a₀.sats e.lang e.payload Catalog Tree k νL (triple M νL)
      (M.succ k) (M.succ (M.succ k)) δ e.atoms.types e.atoms.domain e.atoms.arity e.atoms.high
      e.atoms.cap e.atoms.exceeds a₀.largest a₀.inside a₀.inacc a₀.stretch root mark νH a₀.F Γ
      (M.ordered s t) := by
  intro X hit vm u ut d dd x xt input z zd
  obtain ⟨ud,xd,ua,xa,⟨η,H,Sat,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth,_⟩,b,c,ub,xc,rc⟩ := input
  rw [←map_at e.pm ub,←map_at e.pm xc] at rc
  obtain ⟨g',gm',tu,gt⟩ := e.read_entry (k := k) (X := X) (u := u) (α := νH)
    ⟨η,H,Sat,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth⟩
  have gx := upper_short ut xt ua xa ud xd gt rc
  obtain ⟨r,rd,zr,dr⟩ := IU13B1.Dom.above_both a₀.inc zd dd
  have lt := (ordinal_le a₀.ord ht).1 _ (below_top gap) _ (at_top _ _)
  have bt := below_top (below_le a₀.ord ht lt)
  obtain ⟨τ,w,h,rr,td,ina,wt,wd,wa,we,el,hm,hs,hw,hi,cap,first,second,full,_⟩ :=
    authorized_rows wood seven bt tree empty kw sm tm vm hit rd
  have dt := ina.1.1.1 _ rr _ dr
  have edge := e.exceeds_cut xt wt xa wa xd wd dt kw vm gap ht gm' tu gx hm hs hw
  obtain ⟨i,ri,ib⟩ := (e.auth _ _ _).mp first
  obtain ⟨j,mj,jb⟩ := (e.auth _ _ _).mp second
  have re := (map_at a₀.reg.2.1 ri).symm.trans (map_at a₀.reg.2.1 rt)
  have me := (map_at a₀.reg.2.1 mj).symm.trans (map_at a₀.reg.2.1 mt)
  have step := full.applyAt bt (below_top (below_top a₀.high)) hm hw
  have ar := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ kw)
  obtain ⟨_,rank⟩ := a₀.lev.1
  exact ⟨τ,td,ina.1.1.1 _ rr _ zr,dt,w,wt,wd,wa,hi,cap,edge,el,_,_,(e.pm.2 _ wt).2,
    re ▸ ib,me ▸ jb,rfl,we,_,_,_,h,_,(rank.2 _ bt).2,(a₀.satMap.2 _ bt).2,(e.lm.2 _ wt).2,
    (e.pm.2 _ wt).2,hm,slots_iff.mpr hs,hw,rfl,(cat _ _ _ td ar hm).mpr step⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
