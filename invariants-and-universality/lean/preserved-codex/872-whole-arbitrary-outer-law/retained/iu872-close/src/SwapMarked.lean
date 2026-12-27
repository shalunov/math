import SwapAE

/-!
A marked output must change on replacing the marked input row. After
the old array is fixed, take just one representative of the old output
degree. The new random tape is almost surely not computable from it.
On the other hand the new output computes that tape by the recorded
incidence and projection from the joined draw.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q L I a S J f s i j t v β : V}

/-- A concrete comparison of graphs. The second arithmetic projection
from the draw recovers the fresh tape. -/
theorem swap_below (A : h.ArrayData D q I a) (d : h.Degrees D q L)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (hi : M.E i I) {w : M.El (h.space I h.tape)}
    (wt : M.App w.val i t)
    (inc : M.ComputesAt L f (M.op s (A.draws.eval w).val) i j)
    (out : M.Output f s (A.draws.eval w).val j β)
    (qv : M.App q v β) : h.TuringLe t v := by
  obtain ⟨y,fy,yb⟩ := out
  obtain ⟨fw,fx,draw⟩ := (A.draw_iff _ _).mp (A.draws.rep.2 w)
  obtain ⟨c,_,ic,_⟩ := fx.2 _ hi
  have lower := (h.incidence_iff ff fy ic yb).mp inc
  obtain ⟨u,hu,au,_⟩ := A.param.2 _ hi
  obtain ⟨r,flat,qr⟩ := draw _ hi _ _ _ au wt ic
  have proj := (h.join_proj hu (h.app_mem fw wt).2 (h.app_mem d.cover.1 qr).1 flat).2
  exact h.turing_trans proj ((d.order _ _ _ _ qr qv).mp lower)

end Ops.Model.ArrayData

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {D q L I a S J f s i j K : V}
set_option maxHeartbeats 2000000

/-- A single full computation event suffices. The representative of the
old output is used only inside the proof of its own fresh-row section. -/
theorem swap_changes (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (hs : R s S) (hj : R j J) (hi : R i I)
    (comp : A.Prob (fun x => z.ops.ComputesAt L f (z.ops.op s x.val) i j)) :
    z.ops.AE I (z.model.space I z.model.tape) fun x =>
      z.ops.AE (z.ops.succ z.ops.zero) (z.model.space (z.ops.succ z.ops.zero) z.model.tape)
        fun r => ∃ t w, z.ops.App r.val z.ops.zero t ∧ z.ops.IsFun w I z.model.tape ∧
          z.ops.Agrees i x.val t w ∧ z.ops.Changes A.draw f s x.val w j := by
  have test : z.ops.Internal (z.model.space I D)
      (fun x => z.ops.ComputesAt L f (z.ops.op s x.val) i j) :=
    z.model.intro_test _ (fun x => z.ops.ComputesAt L f (z.ops.op s x) i j)
      (by unfold Ops.ComputesAt; zf_form) (fun _ => Iff.rfl)
  have code := z.model.map_pull (f := A.draws.eval) ⟨A.draw,A.draws.rep⟩ test
  intro k hk
  obtain ⟨O,co,ok⟩ := z.swap_ae A.subset hi code comp k hk
  refine ⟨O,co,fun x => (ok x).imp_left ?_⟩
  intro good
  let input := A.draws.eval x
  obtain ⟨y,hy,fy,_⟩ := ff.2 _ (z.model.op_mem.mpr ⟨hs,input.property⟩)
  obtain ⟨β,hβ,yβ,_⟩ := (z.model.space_iff.mp hy).2 _ hj
  obtain ⟨v,hv,qv⟩ := d.cover.2 _ hβ
  have avoid := z.avoid_oracle z.model.swap_single_sub z.model.ord_next hv
  intro l hl
  obtain ⟨P,cp,hit⟩ := z.model.ae_meet z.model.swap_single_sub good avoid l hl
  refine ⟨P,cp,fun r => (hit r).imp_left ?_⟩
  rintro ⟨⟨t,w,rt,ag,inc⟩,esc⟩
  obtain ⟨y',hy',fy',_⟩ := ff.2 _ (z.model.op_mem.mpr ⟨hs,(A.draws.eval w).property⟩)
  obtain ⟨β',_,yβ',_⟩ := (z.model.space_iff.mp hy').2 _ hj
  refine ⟨t,w.val,rt,z.model.space_iff.mp w.property,ag,input,(A.draws.eval w).val,β,β',
    A.draws.rep.2 x,A.draws.rep.2 w,⟨y,fy,yβ⟩,⟨y',fy',yβ'⟩,?_⟩
  intro same
  apply esc _ rt
  exact A.swap_below d ff hi (w := w) ag.1 inc ⟨y',fy',yβ'⟩ (same ▸ qv)

/-- The exact marked-coordinate instance of the archived Resample test. -/
theorem swap_marked (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (hs : R s S) (hj : R j J)
    (inc : A.Prob (fun x => ∀ a : z.ops.El I, z.ops.App K a.val j ↔
      z.ops.ComputesAt L f (z.ops.op s x.val) a.val j))
    (hi : R i I) (mark : z.ops.App K i j) :
    z.ops.AE I (z.model.space I z.model.tape) fun x =>
      z.ops.AE (z.ops.succ z.ops.zero) (z.model.space (z.ops.succ z.ops.zero) z.model.tape)
        fun r => ∃ t w, z.ops.App r.val z.ops.zero t ∧ z.ops.IsFun w I z.model.tape ∧
          z.ops.Agrees i x.val t w ∧
          (z.ops.App K i j ↔ z.ops.Changes A.draw f s x.val w j) := by
  have comp : A.Prob (fun x => z.ops.ComputesAt L f (z.ops.op s x.val) i j) := by
    intro k hk
    obtain ⟨O,co,ok⟩ := inc k hk
    exact ⟨O,co,fun x => (ok x).imp_left (fun a => (a ⟨i,hi⟩).mp mark)⟩
  intro k hk
  obtain ⟨O,co,ok⟩ := z.swap_changes d A ff hs hj hi comp k hk
  refine ⟨O,co,fun x => (ok x).imp_left ?_⟩
  intro good l hl
  obtain ⟨P,cp,hit⟩ := good l hl
  refine ⟨P,cp,fun r => (hit r).imp_left ?_⟩
  rintro ⟨t,w,rt,fw,ag,change⟩
  exact ⟨t,w,rt,fw,ag,fun _ => change,fun _ => mark⟩

/-- For a parameter with the recorded incidences, the only remaining
resampling tests are precisely those at unmarked rows. -/
theorem swap_resample_iff (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (hs : R s S) (hj : R j J)
    (inc : A.Prob (fun x => ∀ a : z.ops.El I, z.ops.App K a.val j ↔
      z.ops.ComputesAt L f (z.ops.op s x.val) a.val j)) :
    A.Resample K f s j ↔ ∀ i, R i I → ¬ z.ops.App K i j →
      z.ops.AE I (z.model.space I z.model.tape) fun x =>
        z.ops.AE (z.ops.succ z.ops.zero) (z.model.space (z.ops.succ z.ops.zero) z.model.tape)
          fun r => ∃ t w, z.ops.App r.val z.ops.zero t ∧ z.ops.IsFun w I z.model.tape ∧
            z.ops.Agrees i x.val t w ∧
            (z.ops.App K i j ↔ z.ops.Changes A.draw f s x.val w j) := by
  refine ⟨fun all i hi _ => all i hi,?_⟩
  intro rest i hi
  by_cases mark : z.ops.App K i j
  · exact z.swap_marked d A ff hs hj inc hi mark
  · exact rest i hi mark

end ZFAD
end IU872.ZF
