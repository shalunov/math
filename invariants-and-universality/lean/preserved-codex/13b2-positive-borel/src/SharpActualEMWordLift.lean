import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u v W U W' U' g g' : V.obj}
  {Fixed Key Words Z α Y Fixed' Key' Words' Z' α' Y' : V.obj}
  {O C E S Q D F T a b c : V.obj}

/-- Choose a common tagged letter for every internal address. The two
mounts may be presented by independent stocks and interpreted in
different marked levels. -/
private theorem emLiftWord
    (ms : SharpEMMount V V.omega g γ A Fixed Key Words Z α Y)
    (mt : SharpEMMount V V.omega g' γ A Fixed' Key' Words' Z' α' Y')
    (zw : V.sub Z W) (zw' : V.sub Z' W')
    (gm : V.Map g V.omega Z) (gm' : V.Map g' V.omega Z')
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W')
    (vary : ∀ h, V.mem h V.omega →
      (V.app a h = V.app b h ∧ (V.app a h = A ∨ V.mem (V.app a h) (V.succ γ))) ∨
      ∃ k, V.mem k V.omega ∧ V.app a h = V.app g k ∧ V.app b h = V.app g' k) :
    ∃ w, V.mem w Words ∧ V.mem w Words' ∧ V.app α w = a ∧ V.app α' w = b := by
  have fs : Fixed' = Fixed := V.laws.ext _ _ (fun x => (mt.names x).trans (ms.names x).symm)
  subst Fixed'
  have ks : Key' = Key := V.laws.ext _ _ (fun e => (mt.key e).trans (ms.key e).symm)
  subst Key'
  let env := push g (push g' (push a (push b (push Fixed (push V.omega
    (push V.empty (V.env (V.succ V.empty))))))))
  obtain ⟨R,rel⟩ := V.relate V.omega Key env (fun s =>
    (∃ x, V.mem x (s 6) ∧ s 1 = V.ordered (s 9) x ∧
      V.atPair (s 4) (s 0) x ∧ V.atPair (s 5) (s 0) x) ∨
    (∃ k x y, V.mem k (s 7) ∧ s 1 = V.ordered (s 8) k ∧ V.atPair (s 2) k x ∧
      V.atPair (s 3) k y ∧ V.atPair (s 4) (s 0) x ∧ V.atPair (s 5) (s 0) y)) (by int16410)
  change V.Rel V.omega Key R (fun h e =>
    (∃ x, V.mem x Fixed ∧ e = V.ordered (V.succ V.empty) x ∧ V.atPair a h x ∧ V.atPair b h x) ∨
    (∃ k x y, V.mem k V.omega ∧ e = V.ordered V.empty k ∧ V.atPair g k x ∧
      V.atPair g' k y ∧ V.atPair a h x ∧ V.atPair b h y)) at rel
  obtain ⟨w,wm,letter⟩ := select rel (fun h hw => by
    have ha := (am.2 _ hw).2
    have hb := (bm.2 _ hw).2
    rcases vary _ hw with ⟨eq,hf⟩|⟨k,kw,ka,kb⟩
    · have xf := (ms.names _).mpr hf.symm
      exact ⟨_,(ms.key _).mpr (.inr ⟨_,xf,rfl⟩),.inl ⟨_,xf,rfl,ha,eq.symm ▸ hb⟩⟩
    · exact ⟨_,(ms.key _).mpr (.inl ⟨_,kw,rfl⟩),
        .inr ⟨k,_,_,kw,rfl,(gm.2 _ kw).2,(gm'.2 _ kw).2,ka ▸ ha,kb ▸ hb⟩⟩)
  have ww := (ms.words w).mpr wm
  have ww' := (mt.words w).mpr wm
  have same (h) (hw : V.mem h V.omega) :
      V.app (V.app α w) h = V.app a h ∧ V.app (V.app α' w) h = V.app b h := by
    have edge := (wm.2 _ hw).2
    rcases letter _ hw with ⟨x,xf,e,ax,bx⟩|⟨k,x,y,kw,e,gx,gy,ax,by'⟩
    · rw [e] at edge
      exact ⟨(ms.fix _ _ _ ww hw xf edge).trans (map_at am ax).symm,
        (mt.fix _ _ _ ww' hw xf edge).trans (map_at bm bx).symm⟩
    · rw [e] at edge
      exact ⟨(ms.mov _ _ _ ww hw kw edge).trans ((map_at gm gx).trans (map_at am ax).symm),
        (mt.mov _ _ _ ww' hw kw edge).trans ((map_at gm' gy).trans (map_at bm by').symm)⟩
  have aw := sharp_em_map_widen ((ms.full _).mpr ⟨w,ww,rfl⟩) zw
  have bw := sharp_em_map_widen ((mt.full _).mpr ⟨w,ww',rfl⟩) zw'
  exact ⟨w,ww,ww',V.map_ext aw am (fun h hw => (same h hw).1),
    V.map_ext bw bm (fun h hw => (same h hw).2)⟩

/-- The same literal left section transfers all internal codes, allowing
each assignment slot to select its own common moving address. -/
theorem sharp_actual_em_word_lift_slots
    (left : sharpEMWordRows V A γ σ τ L M i u W U g Fixed Key Words Z α Y)
    (right : sharpEMWordRows V A γ σ τ L M j v W' U' g' Fixed' Key' Words' Z' α' Y')
    (f : sharpEMCutFrame V A u W O C E S) (t : sharpEMCutFrame V A v W' Q D F T)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W')
    (vary : ∀ h, V.mem h V.omega →
      (V.app a h = V.app b h ∧ (V.app a h = A ∨ V.mem (V.app a h) (V.succ γ))) ∨
      ∃ k, V.mem k V.omega ∧ V.app a h = V.app g k ∧ V.app b h = V.app g' k)
    (cc : V.mem c C) : V.atPair S c a ↔ V.atPair T c b := by
  obtain ⟨_,_,_,zw,_,⟨gm,ms⟩,⟨_,_,_,frame,_,sec⟩,_⟩ := left
  obtain ⟨_,_,_,zw',_,⟨gm',mt⟩,⟨_,_,_,frame',_,sec'⟩,_⟩ := right
  obtain ⟨_,_,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique f ⟨f.1,frame⟩
  obtain ⟨_,_,rfl,rfl,rfl⟩ := sharp_actual_em_cut_unique t ⟨t.1,frame'⟩
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have cd := (sharp_actual_em_internal_frame_codes G f.2).trans
    (sharp_actual_em_internal_frame_codes G t.2).symm
  obtain ⟨w,ww,ww',wa,wb⟩ := emLiftWord ms mt zw zw' gm gm' am bm vary
  rw [← wa,← wb]
  exact (sec.2 _ _ cc ww).symm.trans (sec'.2 _ _ (cd ▸ cc) ww')

/-- Address two denotes the designated point of each row. Every other
letter used here is the mark or a fixed ordinal at most γ. -/
theorem sharp_actual_em_word_lift
    (left : sharpEMWordRows V A γ σ τ L M i u W U g Fixed Key Words Z α Y)
    (right : sharpEMWordRows V A γ σ τ L M j v W' U' g' Fixed' Key' Words' Z' α' Y')
    (f : sharpEMCutFrame V A u W O C E S) (t : sharpEMCutFrame V A v W' Q D F T)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W')
    (vary : ∀ h, V.mem h V.omega →
      (V.app a h = V.app b h ∧ (V.app a h = A ∨ V.mem (V.app a h) (V.succ γ))) ∨
      (V.app a h = i ∧ V.app b h = j))
    (cc : V.mem c C) : V.atPair S c a ↔ V.atPair T c b := by
  obtain ⟨_,_,_,_,_,q,_⟩ := left.1.2.2.1
  obtain ⟨_,_,_,_,_,r,_⟩ := right.1.2.2.1
  refine sharp_actual_em_word_lift_slots left right f t am bm ?_ cc
  intro h hw
  rcases vary _ hw with fixed|⟨ai,bj⟩
  · exact .inl fixed
  · exact .inr ⟨_,emCompiler_sharp_tag_natural V 2,
      ai.trans (map_at q.1 q.2.2.2.1).symm,bj.trans (map_at r.1 r.2.2.2.1).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
