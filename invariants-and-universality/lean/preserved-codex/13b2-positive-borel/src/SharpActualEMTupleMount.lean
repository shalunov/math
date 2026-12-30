import SharpActualEMBoundedInput
import SharpActualEMTupleStep
import SharpActualEMMountedWords
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop}
  {B U i n s t Fixed Key Words Z α Y Z' α' Y' a b : V.obj}

/-- Select a single tagged letter witnessing both readings at each
internal slot. The selection works even when the moving tuple meets
the fixed alphabet at its endpoint. -/
theorem sharp_actual_em_tuple_word
    (ls : sharpEMFrameLater V U J i n s) (lt : sharpEMFrameLater V U J i n t)
    (ms : SharpEMMount V n s i B Fixed Key Words Z α Y)
    (mt : SharpEMMount V n t i B Fixed Key Words Z' α' Y')
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) :
    ∃ w, V.mem w Words ∧ V.app α w = a ∧ V.app α' w = b := by
  let env := push s (push t (push a (push b (push Fixed (push n
    (push V.empty (V.env (V.succ V.empty))))))))
  obtain ⟨R,rel⟩ := V.relate V.omega Key env (fun u =>
    (∃ x, V.mem x (u 6) ∧ u 1 = V.ordered (u 9) x ∧
      V.atPair (u 4) (u 0) x ∧ V.atPair (u 5) (u 0) x) ∨
    (∃ k x y, V.mem k (u 7) ∧ u 1 = V.ordered (u 8) k ∧
      V.atPair (u 2) k x ∧ V.atPair (u 3) k y ∧
      V.atPair (u 4) (u 0) x ∧ V.atPair (u 5) (u 0) y)) (by int16410)
  change V.Rel V.omega Key R (fun h e =>
    (∃ x, V.mem x Fixed ∧ e = V.ordered (V.succ V.empty) x ∧ V.atPair a h x ∧ V.atPair b h x) ∨
    (∃ k x y, V.mem k n ∧ e = V.ordered V.empty k ∧ V.atPair s k x ∧ V.atPair t k y ∧
      V.atPair a h x ∧ V.atPair b h y)) at rel
  obtain ⟨w,wm,letter⟩ := select rel (fun h hw => by
    have ha := (am.2 _ hw).2
    have hb := (bm.2 _ hw).2
    rcases ab h hw with ⟨eq,fx⟩|⟨k,kn,ka,kb⟩
    · have xf : V.mem (V.app a h) Fixed := (ms.names _).mpr
        (fx.elim Or.inr (fun xi => .inl ((V.mem_succ _ _).mpr (.inl xi))))
      exact ⟨_,(ms.key _).mpr (.inr ⟨_,xf,rfl⟩),.inl ⟨_,xf,rfl,ha,eq.symm ▸ hb⟩⟩
    · exact ⟨_,(ms.key _).mpr (.inl ⟨_,kn,rfl⟩),
        .inr ⟨k,_,_,kn,rfl,(ls.1.2 _ kn).2,(lt.1.2 _ kn).2,ka.symm ▸ ha,kb.symm ▸ hb⟩⟩)
  have ww := (ms.words _).mpr wm
  have read (h : V.obj) (hw : V.mem h V.omega) :
      V.app (V.app α w) h = V.app a h ∧ V.app (V.app α' w) h = V.app b h := by
    have edge := (wm.2 _ hw).2
    rcases letter h hw with ⟨x,xf,e,ax,bx⟩|⟨k,x,y,kn,e,sx,ty,ax,by'⟩
    · rw [e] at edge
      exact ⟨(ms.fix _ _ _ ww hw xf edge).trans (map_at am ax).symm,
        (mt.fix _ _ _ ww hw xf edge).trans (map_at bm bx).symm⟩
    · rw [e] at edge
      exact ⟨(ms.mov _ _ _ ww hw kn edge).trans ((map_at ls.1 sx).trans (map_at am ax).symm),
        (mt.mov _ _ _ ww hw kn edge).trans ((map_at lt.1 ty).trans (map_at bm by').symm)⟩
  have eq {u v X : V.obj} (um : V.Map u V.omega X) (vm : V.Map v V.omega U)
      (agree : ∀ h, V.mem h V.omega → V.app u h = V.app v h) : u = v := by
    have um' : V.Map u V.omega U := ⟨um.1,fun h hw =>
      ⟨(agree _ hw).symm ▸ (vm.2 _ hw).1,(um.2 _ hw).2⟩⟩
    exact V.map_ext um' vm agree
  exact ⟨w,ww,eq ((ms.full _).mpr ⟨w,ww,rfl⟩) am (fun _ hw => (read _ hw).1),
    eq ((mt.full _).mpr ⟨w,ww,rfl⟩) bm (fun _ hw => (read _ hw).2)⟩

end IU13B2.Dyadic.InternalTree.Loom
