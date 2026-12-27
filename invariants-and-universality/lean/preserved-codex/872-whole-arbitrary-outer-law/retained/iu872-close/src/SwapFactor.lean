import SwapMarked

/-!
A factor valid on a full input event gives the entire pattern for that
parameter. In particular the proof does not assume the pattern when
invoking the factor. It transports the factor event to the updated draw
and compares the two restrictions of actual degree tuples.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} {h : M.Model} {D q I a S J f s j i t C G u u' v v' : V}
variable {x w : M.El (h.space I h.tape)}

namespace ArrayData
variable (A : h.ArrayData D q I a)

/-- On a retained coordinate the joined tapes and therefore their
quotients agree, even though the arrays need not have the same draw. -/
private theorem swap_restriction (cover : M.Cover q h.tape D)
    (sub : M.Sub C I) (away : ¬ M.E i C) (ag : M.Agrees i x.val t w.val)
    (fu : M.IsFun u C D) (fv : M.IsFun u' C D)
    (ru : M.Restriction (A.draws.eval x).val C u)
    (rv : M.Restriction (A.draws.eval w).val C u') : u = u' := by
  obtain ⟨fx,_,dx⟩ := (A.draw_iff _ _).mp (A.draws.rep.2 x)
  obtain ⟨_,_,dw⟩ := (A.draw_iff _ _).mp (A.draws.rep.2 w)
  apply h.fun_ext fu fv
  intro k hk b kb
  have ki := sub _ hk
  have ne : k ≠ i := fun e => away (e ▸ hk)
  obtain ⟨r,hr,ar,_⟩ := A.param.2 _ ki
  obtain ⟨y,hy,xy,_⟩ := fx.2 _ ki
  have wy := (ag.2 k ne y).mp xy
  obtain ⟨c,_,kc,_⟩ := fv.2 _ hk
  obtain ⟨l,fl,ql⟩ := dx _ ki _ _ _ ar xy (((ru _ _).mp kb).2)
  obtain ⟨m,fm,qm⟩ := dw _ ki _ _ _ ar wy (((rv _ _).mp kc).2)
  have eq := h.flat_unique (h.tape_sub _ (h.app_mem cover.1 ql).1)
    (h.tape_sub _ (h.app_mem cover.1 qm).1) fl fm
  obtain rfl := h.app_unique cover.1 (eq ▸ ql : M.App q m b) qm
  exact kc

private theorem swap_output_eq {d : V}
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (xv : M.Output f s d j v) (xv' : M.Output f s d j v') : v = v' := by
  obtain ⟨y,fy,yv⟩ := xv
  obtain ⟨y',fy',yv'⟩ := xv'
  obtain rfl := h.app_unique ff fy fy'
  exact h.app_unique (h.space_iff.mp (h.app_mem ff fy).2) yv yv'

private theorem swap_stays (cover : M.Cover q h.tape D)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (sub : M.Sub C I) (away : ¬ M.E i C) (ag : M.Agrees i x.val t w.val)
    (fg : M.IsFun G (h.prod S (h.space C D)) D)
    (old : ∃ u v, M.IsFun u C D ∧ M.Restriction (A.draws.eval x).val C u ∧
      M.App G (M.op s u) v ∧ M.Output f s (A.draws.eval x).val j v)
    (new : ∃ u v, M.IsFun u C D ∧ M.Restriction (A.draws.eval w).val C u ∧
      M.App G (M.op s u) v ∧ M.Output f s (A.draws.eval w).val j v) :
    ¬ M.Changes A.draw f s x.val w.val j := by
  obtain ⟨u,v,fu,ru,gv,ov⟩ := old
  obtain ⟨u',v',fu',ru',gv',ov'⟩ := new
  have eq := A.swap_restriction cover sub away (x := x) (w := w) ag fu fu' ru ru'
  subst u'
  obtain rfl := h.app_unique fg gv gv'
  rintro ⟨d,d',b,b',xd,wd,ob,ob',ne⟩
  rw [h.app_unique A.draws xd (A.draws.rep.2 x)] at ob
  rw [h.app_unique A.draws wd (A.draws.rep.2 w)] at ob'
  exact ne ((swap_output_eq ff ob ov).trans (swap_output_eq ff ov' ob'))

end ArrayData
end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {D q L I a S J f s i j K C G : V}
set_option maxHeartbeats 2000000

/-- A full-event factor through C fixes the output under fresh
resampling outside C. Both the old and the updated factor equations
are used on a common full event. -/
theorem swap_unmarked (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (col : z.ops.Column I K j C)
    (fg : z.ops.IsFun G (z.model.prod S (z.model.space C D)) D)
    (fac : A.Prob (fun x => ∃ u v, z.ops.IsFun u C D ∧ z.ops.Restriction x.val C u ∧
      z.ops.App G (z.ops.op s u) v ∧ z.ops.Output f s x.val j v))
    (hi : R i I) (unmarked : ¬ z.ops.App K i j) :
    z.ops.AE I (z.model.space I z.model.tape) fun x =>
      z.ops.AE (z.ops.succ z.ops.zero) (z.model.space (z.ops.succ z.ops.zero) z.model.tape)
        fun r => ∃ t w, z.ops.App r.val z.ops.zero t ∧ z.ops.IsFun w I z.model.tape ∧
          z.ops.Agrees i x.val t w ∧
          (z.ops.App K i j ↔ z.ops.Changes A.draw f s x.val w j) := by
  let P := fun x => ∃ u v, z.ops.IsFun u C D ∧ z.ops.Restriction x C u ∧
    z.ops.App G (z.ops.op s u) v ∧ z.ops.Output f s x j v
  have test : z.ops.Internal (z.model.space I D) (fun x => P x.val) :=
    z.model.intro_test _ P (by unfold P Ops.Restriction Ops.Output; zf_form) (fun _ => Iff.rfl)
  have code := z.model.map_pull (f := A.draws.eval) ⟨A.draw,A.draws.rep⟩ test
  have updated := z.swap_ae A.subset hi code fac
  have sub : z.ops.Sub C I := fun _ e => ((col _).mp e).1
  have away : ¬ R i C := fun e => unmarked (((col _).mp e).2)
  intro k hk
  obtain ⟨O,co,hit⟩ := z.model.ae_meet A.subset fac updated k hk
  refine ⟨O,co,fun x => (hit x).imp_left ?_⟩
  rintro ⟨old,fresh⟩ l hl
  obtain ⟨U,cu,ok⟩ := fresh l hl
  refine ⟨U,cu,fun r => (ok r).imp_left ?_⟩
  rintro ⟨t,w,rt,ag,new⟩
  have stays := A.swap_stays d.cover ff sub away (x := x) (w := w) ag fg old new
  exact ⟨t,w.val,rt,z.model.space_iff.mp w.property,ag,
    fun e => (unmarked e).elim,fun e => (stays e).elim⟩

/-- No retained index makes the restricted graph the empty function.
Reading G there gives a single output valid with full probability. -/
theorem swap_constant (A : z.model.ArrayData D q I a) (hs : R s S)
    (empty : ∀ i, ¬ R i C)
    (fg : z.ops.IsFun G (z.model.prod S (z.model.space C D)) D)
    (fac : A.Prob (fun x => ∃ u v, z.ops.IsFun u C D ∧ z.ops.Restriction x.val C u ∧
      z.ops.App G (z.ops.op s u) v ∧ z.ops.Output f s x.val j v)) :
    ∃ v, R v D ∧ A.Prob (fun x => z.ops.Output f s x.val j v) := by
  have none : z.ops.IsFun z.ops.zero C D :=
    ⟨fun _ e => (z.model.empty e).elim,fun i e => (empty i e).elim⟩
  obtain ⟨v,hv,gv,_⟩ := fg.2 _ (z.model.op_mem.mpr ⟨hs,z.model.space_iff.mpr none⟩)
  refine ⟨v,hv,?_⟩
  intro k hk
  obtain ⟨O,co,hit⟩ := fac k hk
  refine ⟨O,co,fun x => (hit x).imp_left ?_⟩
  rintro ⟨u,w,fu,_,gw,out⟩
  have eq := z.model.fun_ext fu none (fun i e => (empty i e).elim)
  subst u
  exact z.model.app_unique fg gw gv ▸ out

/-- An actual factor valid before assuming Pattern suffices for all
three archived clauses, including the empty-column implication. -/
theorem swap_pattern_of_factor (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (hs : R s S) (hj : R j J)
    (inc : A.Prob (fun x => ∀ a : z.ops.El I, z.ops.App K a.val j ↔
      z.ops.ComputesAt L f (z.ops.op s x.val) a.val j))
    (col : z.ops.Column I K j C)
    (fg : z.ops.IsFun G (z.model.prod S (z.model.space C D)) D)
    (fac : A.Prob (fun x => ∃ u v, z.ops.IsFun u C D ∧ z.ops.Restriction x.val C u ∧
      z.ops.App G (z.ops.op s u) v ∧ z.ops.Output f s x.val j v)) :
    A.Pattern L K f s j := by
  refine ⟨inc,(z.swap_resample_iff d A ff hs hj inc).mpr ?_,?_⟩
  · exact fun _ hi unmarked => z.swap_unmarked d A ff col fg fac hi unmarked
  · intro empty
    exact z.swap_constant A hs (fun i e => empty ⟨i,((col _).mp e).2⟩) fg fac

end ZFAD
end IU872.ZF
