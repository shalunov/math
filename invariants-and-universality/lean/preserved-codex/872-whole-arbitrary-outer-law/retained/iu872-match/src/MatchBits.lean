import DyadicAE
import Statement872
import JoinCone

/-!
Removing one initial bit is composition with successor. Restoring that bit is
primitive recursion from zero or one with step reading the previous index.
Induction in the structure gives invariance at every internal cutoff. The
result for degree arrays then uses the actual interleaving projections.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {n x y z w t u D q L I a : V}

set_option maxHeartbeats 2000000

private theorem tail_shift (hx : M.E x h.tape) :
    ∃ t, M.E t h.tape ∧ h.TuringLe t x ∧
      ∀ i, M.E i M.N → ∀ v, M.App t i v ↔ M.App x (M.succ i) v := by
  obtain ⟨_,hs,es⟩ := h.rec_succ x
  have fx := h.space_iff.mp (h.tape_sub _ hx)
  obtain ⟨t,ht,et⟩ := h.rec_comp ⟨fx,h.turing_refl x⟩ hs
  have eq (i) (hi : M.E i M.N) (v) : M.App t i v ↔ M.App x (M.succ i) v := by
    refine ⟨fun tv => ?_,fun xv => et (es _ hi) xv⟩
    obtain ⟨w,_,xw,_⟩ := fx.2 _ (h.ind.2 _ hi)
    exact h.app_unique ht.1 (et (es _ hi) xw) tv ▸ xw
  have bit {i v} (hi : M.E i M.N) (a : M.App t i v) : M.E v M.two :=
    (h.app_mem (h.space_iff.mp hx) ((eq i hi v).mp a)).2
  refine ⟨t,h.space_iff.mpr ⟨?_,?_⟩,ht.2,eq⟩
  · intro e he
    obtain ⟨i,v,hi,_,rfl⟩ := ht.1.1 _ he
    exact ⟨i,v,hi,bit (v := v) hi he,rfl⟩
  · intro i hi
    obtain ⟨v,_,a,e⟩ := ht.1.2 _ hi
    exact ⟨v,bit hi a,a,e⟩

private theorem tail_restore (hx : M.E x h.tape) (ht : M.E t h.tape)
    (shift : ∀ i, M.E i M.N → ∀ v, M.App t i v ↔ M.App x (M.succ i) v) :
    h.TuringLe x t := by
  obtain ⟨b,hb,xb,_⟩ := (h.space_iff.mp hx).2 _ h.ind.1
  obtain ⟨_,hz,ez⟩ := h.rec_zero t
  have init : ∃ f, (M.IsFun f M.N M.N ∧ h.TuringLe f t) ∧ M.App f M.zero b := by
    rcases h.succ.mp hb with b0|rfl
    · obtain rfl := (h.succ.mp b0).resolve_left h.empty
      exact ⟨_,hz,ez _ h.ind.1⟩
    · obtain ⟨_,hs,es⟩ := h.rec_succ t
      obtain ⟨_,hf,ef⟩ := h.rec_comp hs hz
      exact ⟨_,hf,ef (ez _ h.ind.1) (es _ h.ind.1)⟩
  obtain ⟨_,hf,fb⟩ := init
  obtain ⟨_,hl,el⟩ := h.rec_left t
  obtain ⟨_,hr,er⟩ := h.rec_right t
  obtain ⟨_,hi,ei⟩ := h.rec_comp hl hr
  obtain ⟨_,hg,eg⟩ := h.rec_comp ⟨h.space_iff.mp (h.tape_sub _ ht),h.turing_refl t⟩ hi
  obtain ⟨p,hp,pz,ps⟩ := h.rec_prim hf hg
  obtain ⟨_,hu,eu⟩ := h.rec_id t
  obtain ⟨_,hm,em⟩ := h.rec_pair hz hu
  obtain ⟨d,hd,ed⟩ := h.rec_comp hp hm
  have fx := h.space_iff.mp (h.tape_sub _ hx)
  have eq : x = d := by
    apply h.fun_ext fx hd.1
    intro n hn v xv
    obtain ⟨m,_,e,_⟩ := h.pair_table_total h.ind.1 hn
    apply ed (em (ez _ hn) (eu _ hn) e)
    rcases h.predecessor hn with rfl|⟨i,ii,rfl⟩
    · obtain rfl := h.app_unique fx xb xv
      exact pz e fb
    · obtain ⟨k,hk,ek,_⟩ := h.pair_table_total h.ind.1 ii
      obtain ⟨a,ha,ka,_⟩ := hp.1.2 _ hk
      obtain ⟨j,hj,ej,_⟩ := h.pair_table_total ii ha
      obtain ⟨l,_,el',_⟩ := h.pair_table_total h.ind.1 hj
      exact ps ek ka ej el' (eg (ei (er el') (el ej)) ((shift i ii v).mpr xv)) e
  exact eq.symm ▸ hd.2

private theorem tail_le (hn : M.E n M.N) (hx : M.E x h.tape) (hy : M.E y h.tape)
    (agree : ∀ j, M.E j M.N → ¬ M.E j n → ∀ v, M.App x j v ↔ M.App y j v) :
    h.TuringLe x y := by
  let p := fun n => ∀ x y, M.E x h.tape → M.E y h.tape →
    (∀ j, M.E j M.N → ¬ M.E j n → ∀ v, M.App x j v ↔ M.App y j v) → h.TuringLe x y
  have form : M.FO p := by
    unfold p
    apply FO.all
    apply FO.all
    apply FO.imp
    · zf_form
    apply FO.imp
    · zf_form
    apply FO.imp
    · zf_form
    · exact FO.subst₂ (p := h.TuringLe) h.turing_fo (.prev .last) .last
  refine h.nat_ind p form ?_ ?_ hn x y hx hy agree
  · intro x y hx hy a
    have eq := h.fun_ext (h.space_iff.mp hx) (h.space_iff.mp hy)
      (fun j hj v => (a j hj h.empty v).mp)
    exact eq ▸ h.turing_refl x
  · intro i hi ih x y hx hy a
    obtain ⟨r,hr,_,sr⟩ := h.tail_shift hx
    obtain ⟨s,hs,sy,ss⟩ := h.tail_shift hy
    have rs : h.TuringLe r s := by
      apply ih r s hr hs
      intro j hj nj v
      have ns : ¬ M.E (M.succ j) (M.succ i) := fun e => nj (h.ord_prev hi e)
      exact (sr _ hj v).trans ((a _ (h.ind.2 _ hj) ns v).trans (ss _ hj v).symm)
    exact h.turing_trans (h.tail_restore hx hr sr) (h.turing_trans rs sy)

/-- Changing an internally finite initial segment preserves Turing degree. -/
theorem tail_same_degree (hn : M.E n M.N) (hx : M.E x h.tape) (hy : M.E y h.tape)
    (agree : ∀ j, M.E j M.N → ¬ M.E j n → ∀ v, M.App x j v ↔ M.App y j v) :
    h.SameDegree x y :=
  ⟨h.tail_le hn hx hy agree,h.tail_le hn hy hx (fun j hj nj v => (agree j hj nj v).symm)⟩

/-- The common parameter contributes identically to both joins. -/
private theorem joined_degree (d : h.Degrees D q L) {p r s b c : V}
    (hp : M.E p h.tape) (ht : M.E t h.tape) (hu : M.E u h.tape)
    (tu : h.SameDegree t u) (fr : M.Flattens p t r) (fs : M.Flattens p u s)
    (rb : M.App q r b) (sc : M.App q s c) : b = c := by
  have hr := (h.app_mem d.cover.1 rb).1
  have hs := (h.app_mem d.cover.1 sc).1
  obtain ⟨pr,tr⟩ := h.join_proj hp ht hr fr
  obtain ⟨ps,us⟩ := h.join_proj hp hu hs fs
  exact (d.kernel _ _ _ _ rb sc).mpr
    ⟨h.join_le hp ht hr fr ps (h.turing_trans tu.1 us),
     h.join_le hp hu hs fs pr (h.turing_trans tu.2 tr)⟩

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)

/-- The actual draw is invariant under coordinatewise degree equivalence.
The hypotheses use only graph applications in the underlying model. -/
theorem draw_same_degrees (d : h.Degrees D q L)
    (zx : M.App A.draw z x) (wy : M.App A.draw w y)
    (agree : ∀ i, M.E i I → ∀ t u, M.App z i t → M.App w i u → h.SameDegree t u) :
    x = y := by
  obtain ⟨fz,fx,dx⟩ := (A.draw_iff _ _).mp zx
  obtain ⟨fw,fy,dy⟩ := (A.draw_iff _ _).mp wy
  apply h.fun_ext fx fy
  intro i hi b xb
  obtain ⟨c,_,yc,_⟩ := fy.2 _ hi
  obtain ⟨p,hp,ap,_⟩ := A.param.2 _ hi
  obtain ⟨t,ht,zt,_⟩ := fz.2 _ hi
  obtain ⟨u,hu,wu,_⟩ := fw.2 _ hi
  obtain ⟨r,fr,rb⟩ := dx _ hi _ _ _ ap zt xb
  obtain ⟨s,fs,sc⟩ := dy _ hi _ _ _ ap wu yc
  have eq := h.joined_degree d hp ht hu (agree _ hi _ _ zt wu) fr fs rb sc
  exact eq.symm ▸ yc

/-- All rows can be changed simultaneously below a common internal cutoff. -/
theorem draw_tail (d : h.Degrees D q L) (hn : M.E n M.N)
    (zx : M.App A.draw z x) (wy : M.App A.draw w y)
    (agree : ∀ i, M.E i I → ∀ t u, M.App z i t → M.App w i u →
      ∀ j, M.E j M.N → ¬ M.E j n → ∀ v, M.App t j v ↔ M.App u j v) :
    x = y := by
  apply A.draw_same_degrees d zx wy
  intro i hi t u zt wu
  have ht := (h.app_mem ((A.draw_iff _ _).mp zx).1 zt).2
  have hu := (h.app_mem ((A.draw_iff _ _).mp wy).1 wu).2
  exact h.tail_same_degree hn ht hu (agree i hi t u zt wu)

end ArrayData
end IU872.ZF.Ops.Model
