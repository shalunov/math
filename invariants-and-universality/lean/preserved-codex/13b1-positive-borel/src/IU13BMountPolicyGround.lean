import IU13BMountPolicyStable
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

theorem Scheme.stable (bx : b.X = M.two)
    (safe : M.mem (M.ordered M.empty (M.ordered M.empty M.empty)) S)
    (step : M.atPair d₀.A (M.ordered M.empty M.empty) a) :
    ∃ N typ act, Stable M Clock d₀.H N d₀.Length d₀.Moves I Z O₀ raw d₀.A typ act
        (M.ordered M.empty M.empty) ∧
      (∀ h, M.mem h N ↔ M.mem h d₀.H ∧ M.mem (M.ordered M.empty h) S) ∧
      ∀ h y, M.mem h N → M.atPair d₀.A h y →
        ∃ r : GStarRound M, M.app typ (M.ordered h y) = M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
          y = IITriple M r.l r.t r.u ∧ GStarI b r := by
  obtain ⟨N,n⟩ := M.cut d₀.H (push M.empty (M.env S))
    (fun a => ∃ w, w = M.ordered (a 1) (a 0) ∧ M.mem w (a 2)) (by sets16410)
  have cut h : M.mem h N ↔ M.mem h d₀.H ∧ M.mem (M.ordered M.empty h) S :=
    (n h).trans (and_congr_right fun _ =>
      ⟨fun ⟨_,rfl,u⟩ => u,fun u => ⟨_,rfl,u⟩⟩)
  have start := (q.key step).1
  obtain ⟨_,_,_,_,_,z,_⟩ := q.picked safe step
  obtain ⟨typ,tm,choice⟩ := q.type_map z
  obtain ⟨act,am,advance⟩ := q.raw_map bx
  have showAt h y (hn : M.mem h N) (hy : M.atPair d₀.A h y) :
      ∃ r : GStarRound M, M.app typ (M.ordered h y) = M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
        y = IITriple M r.l r.t r.u ∧ GStarI b r ∧ M.atPair d₀.Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
        M.mem (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r)) Z ∧ M.mem (M.ordered M.two (M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r))) S := by
    obtain ⟨hh,hs⟩ := (cut _).mp hn
    obtain ⟨r,_,_,move,tag,post,_,typed,eq,mem⟩ := q.picked hs hy
    have key := (q.key hy).2.2
    have yp := (q.graph.answer key).1
    have a' := q.policies.safe_other hs (q.graph.history hh).2 yp ((q.graph.first hh yp).mpr ⟨_,rfl,hy⟩)
    exact ⟨r,(ordered_inj (M := M) ((choice _ key a').symm.trans eq)).2,move,typed,tag,post,mem⟩
  have inp := q.data.pairs
  rw [bx] at inp
  have root := (ordered_inj (M := M) (q.mount.decode _ start).2).1.symm
  refine ⟨N,typ,act,⟨q.clk,fun _ h => ((cut _).mp h).1,(cut _).mpr ⟨start,safe⟩,
    q.mount.len,root,q.data.keys,tm,am,inp,q.data.action,?_⟩,cut,?_⟩
  · intro h y hn _ hy v x xt play
    obtain ⟨r,eq,_,_,tag,post,mem⟩ := showAt _ _ hn hy
    have e : v = M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r) := eq
    have hz := (cut _).mp hn |>.1
    have len := (q.mount.len.2 _ hz)
    have zv := e.symm ▸ post
    have zs : M.mem (M.ordered M.two v) S := e.symm ▸ mem
    obtain ⟨_,hp,edge⟩ := q.run_digit zv (bx.symm ▸ xt)
    have hs : M.mem (M.ordered M.empty (M.app raw (M.ordered v x))) S := by
      by_cases zt : M.mem (M.ordered M.two v) T
      · exact q.policies.safe_other zs zt (q.graph.history hp).1 edge
      obtain ⟨k,kw,even|odd⟩ := q.clk.2.2.2.2 _ len.1
      · have hx := play ⟨k,even.symm ▸ (q.clk.1.2 _ kw).2⟩
        rw [hx]
        exact (advance v zv zs zt).1
      exact (zt (by rw [e]; exact q.graph.odd q.clk kw post (odd ▸ len.2))).elim
    refine ⟨(cut _).mpr ⟨hp,hs⟩,?_⟩
    have a' := (q.ranked tag)
    have pk := q.mount.replace a'.2.1 (bx.symm ▸ xt)
    rw [e,q.data.rawRead _ r x hz post (bx.symm ▸ xt) pk]
    exact (q.data.appendRead _ _ hz pk).1
  intro h y hn hy
  obtain ⟨r,eq,move,typed,_⟩ := showAt _ _ hn hy
  exact ⟨r,eq,move,typed⟩

end Policies
end Arena
end IU13B1.Neeman
