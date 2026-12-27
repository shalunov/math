import IU11121DensityField
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

include P Q in
theorem fresh_view (ha : Positive V.toSets b g a) (hd : Positive V.toSets b' g' d) :
    ∃ u, FiniteSubset V.toSets u j ∧ ∀ h p t s, Lens V j x i y h p → Away V h i u →
      Pre V.toSets x p d t → Intersection V.toSets a t s → Positive V.toSets b g s := by
  obtain ⟨A,B,ha',hb,qa⟩ := P.above_zero ha
  obtain ⟨C,D,hc,hd',qd⟩ := Q.above_zero hd
  have hm := times_pos (times_pos hb hd') (next_pos (loss V))
  obtain ⟨r,v,rc,qr,dv,lv⟩ := P.approx_field ha.1 qa hm
  obtain ⟨l,w,lc,ql,dw,lw⟩ := Q.approx_field hd.1 qd hm
  obtain ⟨_,u,uj,cr⟩ := (P.led.1 _).mp rc
  refine ⟨u,uj,?_⟩
  intro h p t s Ls away pre meet
  have ht := (Ls.law P Q hd.1 pre).1
  have hs := P.cap ha.1 ht meet
  refine ⟨hs,?_⟩
  intro nil
  obtain ⟨z,pz⟩ := project_event (V := V) Ls.mp w
  obtain ⟨hz,ez⟩ := Ls.law P Q (Q.diff (Q.field lc) hd.1 dw) pz
  obtain ⟨q,pq⟩ := project_event (V := V) Ls.mp l
  obtain ⟨e,me⟩ := intersection V.laws r q
  have mix : Mix V r x p l e := fun o => (me _).trans (and_congr_right fun _ => pq o)
  obtain ⟨ec,_,_,_,_,hf,hh,wr,wl,we⟩ := Ls.field_mass P Q rc lc uj cr away mix
  have high := tensor_high ha' hb hc hd' hf hh wr wl we qr ql (loss V)
  have bound := P.tiny_mix (P.diff (P.field rc) ha.1 dv) hz (P.field ec) hs nil lv
    (by unfold cost; rw [ez]; exact lw) (by
      intro o ho
      obtain ⟨ro,ox,ol⟩ := (mix _).mp ho
      rw [dv,pz,dw,meet,pre]
      tauto) hm
  exact (plus_incr _ N.one_pos).not_ge (high.trans bound)

include P Q L' in
theorem Lens.law_readout (hd : V.mem d b') :
    ∃ t, V.mem t b ∧ Pre V.toSets x p d t ∧ V.app g t = V.app g' d ∧
      Factor V j x b t := by
  obtain ⟨t,ht,pr⟩ := (L'.meas P Q).2 _ hd
  exact ⟨t,ht,pr,(L'.law P Q hd pr).2,factor_event P.alg ht⟩

end
end IU11121.ProductSpace
