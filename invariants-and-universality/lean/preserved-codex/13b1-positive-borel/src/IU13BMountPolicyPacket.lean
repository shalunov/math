import IU13BMountPolicyScheme
import IU13BMountPolicyEdges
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

theorem Scheme.ranked {r : GStarRound M} (hr : M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r)) :
    M.mem h d₀.H ∧ M.mem (IU13B2.Dyadic.InternalTree.Loom.packet r) d₀.Packets ∧ r.n = M.app d₀.Length h ∧
    M.Map r.t r.k M.omega ∧ M.Map r.s r.k b.X ∧ M.sub r.s (M.app d₀.Inputs h) := by
  obtain ⟨h',pkt,hh,pk,e⟩ := q.mount.ranked.1 _ hr
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨r',ep,_,_,_,tm,_,_,_,sm⟩ := (history_packet_nominal q.mount.packets _).mp pk
  obtain rfl := packet_inj ep
  obtain ⟨n,l,k,t,u,w,x,s,xs,fields,hn,hx,_,sub⟩ := (q.mount.ranked.2 _ _ hh pk).mp hr
  let a : GStarRound M := ⟨n,l,k,t,u,w,x,s⟩
  have eq : IU13B2.Dyadic.InternalTree.Loom.packet r = IU13B2.Dyadic.InternalTree.Loom.packet a := by
    obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,eq⟩ := fields
    exact eq
  have same := packet_inj eq
  have en : r.n = n := congrArg GStarRound.n same
  have es : r.s = s := congrArg GStarRound.s same
  exact ⟨hh,pk,en.trans (map_at q.mount.len hn).symm,tm,sm,by rw [es,map_at q.mount.inputs hx];exact sub⟩

theorem Scheme.key {h a : M.obj} (ha : M.atPair d₀.A h a) :
    M.mem h d₀.H ∧ M.mem a d₀.Moves ∧ M.mem (M.ordered h a) I := by
  obtain ⟨h',a',hh,aa,e⟩ := q.mount.phase.1 _ ha
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨hh,aa,(q.data.keys _).mpr ⟨_,_,hh,aa,rfl⟩⟩

theorem Scheme.offer {r : GStarRound M} (hh : M.mem h d₀.H)
    (move : M.atPair d₀.A h (IITriple M r.l r.t r.u))
    (hr : M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r)) :
    GStarII b r rankX (M.app d₀.Prev h) (M.app d₀.Lens h)
      (M.app d₀.Words h) (M.app d₀.Subtypes h) (M.app d₀.Inputs h) := by
  obtain ⟨a,ha,an,eq,leg⟩ := (q.mount.rows _ hh _ (q.key move).2.1).mp move
  obtain ⟨hl,tmp⟩ := ordered_inj (M := M) eq
  obtain ⟨ht,hu⟩ := ordered_inj (M := M) tmp
  obtain ⟨_,_,rn,tm,sm,sub⟩ := q.ranked hr
  obtain ⟨_,_,_,am,ss,su⟩ := q.ranked ha
  have kn : r.k = a.k := by
    rw [ht] at tm
    exact M.laws.ext _ _ fun i =>
      ⟨fun ik => (pair_domain am (tm.2 _ ik).2).1,
       fun ik => (pair_domain tm (am.2 _ ik).2).1⟩
  have sp : r.s = a.s := by
    rw [kn] at sm
    have read := (q.mount.reads _ hh).2.2.2.1
    exact M.map_ext sm ss fun i hi =>
      (map_at read (sub _ (sm.2 _ hi).2)).symm.trans (map_at read (su _ (ss.2 _ hi).2))
  unfold GStarII
  rw [rn,←an,kn,ht,hl,hu,sp]
  exact leg

end Policies
end Arena
end IU13B1.Neeman
