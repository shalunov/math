import IU13BNativeRule5MountRaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

variable {b : GStarAtoms V} {d : Book V}
variable {δ W θ Tower Tree T Clock K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
  Marks Lang Raw Names F PP Par Var EncName namedδ rankX Bound Pairs Real : V.obj}

variable {J Z Kraw append raw ii typ X root inp G full : V.obj}

/-- Only an actually selected reply is needed at each dated position.
Irrelevant moves need no typed response. -/
def Replies (V : ZFCModel.{0}) (b : GStarAtoms V) (ii typ G : V.obj) : Prop :=
  ∀ j, V.mem j V.omega →
    let h := V.app G j
    let y := V.app ii h
    ∃ r : GStarRound V, V.app typ (V.ordered h y) = V.ordered h (packet r) ∧
      y = IITriple V r.l r.t r.u ∧ GStarI b r

theorem RawTables.selected_append (tab : RawTables V b d J Z Kraw append raw)
    (book : Mounted V b Payload Marks rankX d)
    (im : V.Map ii d.H d.Moves) (tm : V.Map typ J Z)
    (out : OutputHistory V d.H b.X d.Length ii typ raw root X inp G)
    (reply : Replies V b ii typ G) {j : V.obj} (jw : V.mem j V.omega) :
    let h := V.app G j
    let next := V.app G (V.succ j)
    V.sub (V.app d.Tape h) (V.app d.Tape next) ∧
    ∃ r : GStarRound V, V.app (V.app d.Tape next) j = packet r ∧
      r.x = V.app inp j ∧ V.app ii h = IITriple V r.l r.t r.u ∧ GStarI b r := by
  intro h next
  obtain ⟨input,gm,_,run⟩ := out
  have hh := (gm.2 _ jw).1
  obtain ⟨_,_,clock,n,y,k,z,c,w,ln,iy,rfl,tz,xc,rfl,ar⟩ := run j jw
  have en := (map_at book.len ln).symm.trans clock
  subst n
  obtain ⟨r,shape,move,legal⟩ := reply j jw
  have ky := (tab.keys _).mpr ⟨_,_,hh,(pair_domain im iy).2,rfl⟩
  rw [map_at im iy] at shape
  have ep := (map_at tm tz).symm.trans shape
  subst z
  have hz := (pair_domain tm tz).2
  obtain ⟨h',p,_,hp,e⟩ := (tab.posts _).mp hz
  obtain ⟨_,eq⟩ := ordered_inj (M:=V) e
  subst p
  have bc := (pair_domain input xc).2
  have pa := book.replace hp bc
  have act := (map_at tab.action ar).symm.trans (tab.rawRead _ r c hh hz bc pa)
  obtain ⟨_,sub,last⟩ := tab.appendRead _ _ hh pa
  rw [clock] at last
  change next = _ at act
  rw [act]
  exact ⟨sub,withRaw r c,last,(map_at input xc).symm,move,legal⟩

/-- The selected run determines raw input, II triple and typed reply
on the common full tape. -/
theorem RawTables.selected_full (tab : RawTables V b d J Z Kraw append raw)
    (book : Mounted V b Payload Marks rankX d)
    (im : V.Map ii d.H d.Moves) (tm : V.Map typ J Z)
    (out : OutputHistory V d.H b.X d.Length ii typ raw root X inp G)
    (reply : Replies V b ii typ G) (fm : V.Map full V.omega d.Packets)
    (prefixes : ∀ n, V.mem n V.omega → V.sub (V.app d.Tape (V.app G n)) full)
    {j : V.obj} (jw : V.mem j V.omega) :
    ∃ r : GStarRound V, V.app full j = packet r ∧ r.x = V.app inp j ∧
      V.app ii (V.app G j) = IITriple V r.l r.t r.u ∧ GStarI b r := by
  obtain ⟨_,r,p,x,y,typed⟩ := tab.selected_append book im tm out reply jw
  have js := V.laws.infinity.1.2 _ jw
  have pm := (book.decode _ (out.2.1.2 _ js).1).1
  rw [(out.2.2.2 _ js).2.2.1] at pm
  have read := (pm.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  exact ⟨r,(map_at fm (prefixes _ js _ read)).trans p,x,y,typed⟩

end IU13B1.NativeGstar.Rule5Mount
