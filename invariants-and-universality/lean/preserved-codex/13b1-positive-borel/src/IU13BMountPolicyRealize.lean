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

theorem Scheme.register (r : GStarRound M) (hh : M.mem h d₀.H)
    (nh : r.n = M.app d₀.Length h) (lw : M.mem r.l M.omega)
    (u : GStarII b r rankX (M.app d₀.Prev h) (M.app d₀.Lens h)
        (M.app d₀.Words h) (M.app d₀.Subtypes h) (M.app d₀.Inputs h))
    (w : M.mem r.w b.types) (x : M.mem r.x b.X) :
    M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧ M.atPair d₀.A h (IITriple M r.l r.t r.u) := by
  have move := (q.mount.moves _).mpr ⟨r.l,r.k,r.t,r.u,rfl,lw,u.2.1,u.2.2.1,u.2.2.2.1⟩
  have need := u
  obtain ⟨nw,kw,tm,ut,_,_,xs,sm,read,_⟩ := need
  have mem := (history_packet_nominal q.mount.packets _).mpr
    ⟨r,rfl,nw,lw,kw,tm,ut,w,x,sm⟩
  have sub : M.sub r.s (M.app d₀.Inputs h) := by
    intro z zs
    obtain ⟨i,ik,rfl⟩ := sm.1 _ zs
    rw [(read _ ik).2]
    exact (xs.2 _ (read _ ik).1).2
  have tag : M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r) := by
    refine (q.mount.ranked.2 _ _ hh mem).mpr ⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,_,
      ?_,nh.symm ▸ (q.mount.len.2 _ hh).2,(q.mount.inputs.2 _ hh).2,xs,sub⟩
    exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨tag,(q.mount.rows _ hh _ move).mpr ⟨r,tag,nh,rfl,u⟩⟩

theorem Scheme.response (r : GStarRound M) (rx : r.x = M.empty)
    (hr : M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r)) (w : GStarI b r)
    (move : M.atPair d₀.A h (IITriple M r.l r.t r.u)) :
    let first := M.ordered M.empty h
    let mid := M.ordered M.one (M.ordered h (IITriple M r.l r.t r.u))
    let last := M.ordered M.two (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r))
    M.mem mid P ∧ M.mem last P ∧ M.atPair J first mid ∧ M.atPair J mid last := by
  obtain ⟨hh,pk,_⟩ := q.ranked hr
  have key := (q.key move).2.2
  have kp := (q.graph.answer key).1
  have z := (q.data.posts _).mpr ⟨_,_,hh,pk,rfl⟩
  have zp := q.graph.post z
  exact ⟨kp,zp,(q.graph.first hh kp).mpr ⟨_,rfl,move⟩,
    (q.graph.second key zp).mpr ⟨_,rfl,(q.legal.2 _ _ key z).mpr
      ((type_edge _ _ _ _).mpr ⟨h,r,rfl,rfl,hr,rx,w⟩)⟩⟩

end Policies
end Arena
end IU13B1.Neeman
