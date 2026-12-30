import IU13BMountPolicyPacket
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000
variable {K₀ O₀ : M.obj}
variable (q : Scheme M b d₀ Payload Marks rankX Clock I Z O₀ append raw E P T J G K F A f S B g)
include q

theorem Scheme.selected (hh : M.mem h d₀.H)
    (first : M.atPair J (M.ordered M.empty h) y)
    (second : M.atPair J y z)
    (yp : M.mem y P) (zp : M.mem z P) :
    ∃ r : GStarRound M, r.n = M.app d₀.Length h ∧ r.x = M.empty ∧
      y = M.ordered M.one (M.ordered h (IITriple M r.l r.t r.u)) ∧
      z = M.ordered M.two (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r)) ∧
      M.atPair d₀.A h (IITriple M r.l r.t r.u) ∧ M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
      M.mem (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r)) Z ∧
      GStarII b r rankX (M.app d₀.Prev h) (M.app d₀.Lens h)
        (M.app d₀.Words h) (M.app d₀.Subtypes h) (M.app d₀.Inputs h) ∧ GStarI b r := by
  obtain ⟨a,rfl,ha⟩ := (q.graph.first hh yp).mp first
  have key := (q.key ha).2.2
  obtain ⟨v,rfl,kv⟩ := (q.graph.second key zp).mp second
  obtain ⟨i,v',_,vz,e⟩ := q.legal.1 _ kv
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨h',r,eqv,rfl,rk,x0,leg⟩ := (type_edge _ _ _ _).mp ((q.legal.2 _ _ key vz).mp kv)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eqv
  exact ⟨r,(q.ranked rk).2.2.1,x0,rfl,rfl,ha,rk,vz,q.offer hh ha rk,leg⟩

theorem Scheme.finish {r : GStarRound M} (hr : M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r))
    (last : M.atPair J (M.ordered M.two (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r))) y) (yp : M.mem y P) :
    ∃ x h', M.mem x b.X ∧ M.mem h' d₀.H ∧ y = M.ordered M.empty h' ∧
      M.atPair raw (M.ordered (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r)) x) h' ∧
      M.app d₀.Length h' = M.succ r.n ∧ M.sub (M.app d₀.Tape h) (M.app d₀.Tape h') ∧
      M.app (M.app d₀.Tape h') r.n = IU13B2.Dyadic.InternalTree.Loom.packet (withRaw r x) ∧
      GStarRaw b (withRaw r x) (M.app d₀.Inputs h') := by
  obtain ⟨hh,pk,en,_⟩ := q.ranked hr
  have zz := (q.data.posts _).mpr ⟨_,_,hh,pk,rfl⟩
  obtain ⟨x,h',rfl,raw'⟩ := (q.graph.third zz yp).mp last
  obtain ⟨ux,hx⟩ := pair_domain q.data.action raw'
  obtain ⟨_,_,_,xb,e⟩ := (q.data.pairs _).mp ux
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  have p := q.mount.replace pk xb
  have eq := (map_at q.data.action raw').symm.trans (q.data.rawRead _ r x hh zz xb p)
  obtain ⟨len,sub,top⟩ := q.data.appendRead _ _ hh p
  rw [← eq,←en] at len top
  rw [← eq] at sub
  have reads := q.mount.reads _ hx
  have rx := (reads.2.2.2.2.2.2.2 r.n (by rw [len];exact at_top _ _) (withRaw r x) top).2.2.2.1
  exact ⟨x,_,xb,hx,rfl,raw',len,sub,top,xb,len ▸ reads.2.2.2.1,rx⟩

end Policies
end Arena
end IU13B1.Neeman
