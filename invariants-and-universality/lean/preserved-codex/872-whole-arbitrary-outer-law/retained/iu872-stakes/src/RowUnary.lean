import RowEscape

/-! Freeze all coordinates except i and assemble the actual function on
degrees. No selector on the quotient or on raw tapes is required. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

def OneRow (M : Ops V) (x i u t : V) :=
  ∀ j v, M.App t j v ↔ (j = i ∧ v = u) ∨ (¬ j = i ∧ M.App x j v)

theorem one_row (x : X) (hi : M.E i I) {u : V} (hu : M.E u D) :
    ∃ t : X, OneRow M x.val i u t.val := by
  have fx := h.space_iff.mp x.property
  let p := fun j v => (j = i ∧ v = u) ∨ (¬ j = i ∧ M.App x.val j v)
  have ex (j) (hj : M.E j I) : ∃ v, M.E v D ∧ p j v ∧ ∀ w, M.E w D → p j w → w = v := by
    by_cases e : j = i
    · exact ⟨u,hu,.inl ⟨e,rfl⟩,fun _ _ o => (o.resolve_right (fun a => a.1 e)).2⟩
    · obtain ⟨v,hv,iv,b⟩ := fx.2 _ hj
      exact ⟨v,hv,.inr ⟨e,iv⟩,fun _ _ o => b _ (o.resolve_left (fun a => e a.1)).2⟩
  obtain ⟨t,ft,et⟩ := h.function I D p (by unfold p; zf_form) ex
  refine ⟨⟨t,h.space_iff.mpr ft⟩,fun j v => (et j v).trans ⟨fun a => a.2.2,?_⟩⟩
  rintro (e|e)
  · obtain ⟨rfl,rfl⟩ := e
    exact ⟨hi,hu,.inl ⟨rfl,rfl⟩⟩
  · have a := h.app_mem fx e.2
    exact ⟨a.1,a.2,.inr e⟩

theorem one_slice (x : X) (hi : M.E i I) (ef : ∀ j, M.E j F ↔ M.E j I ∧ ¬ j = i)
    (fg : M.IsFun G (h.space I D) D) :
    ∃ g, M.IsFun g D D ∧ ∀ (y : X) u v, M.App y.val i u →
      (M.App g u v ↔ M.App G (h.hybrid F x y).val v) := by
  let p := fun u v => ∃ t, M.E t (h.space I D) ∧ OneRow M x.val i u t ∧ M.App G t v
  have unique {u t s} (ht : M.E t (h.space I D)) (hs : M.E s (h.space I D))
      (et : OneRow M x.val i u t) (es : OneRow M x.val i u s) : t = s :=
    h.fun_ext (h.space_iff.mp ht) (h.space_iff.mp hs)
      fun j _ v e => (es _ _).mpr ((et j v).mp e)
  have ex (u) (hu : M.E u D) : ∃ v, M.E v D ∧ p u v ∧ ∀ w, M.E w D → p u w → w = v := by
    obtain ⟨t,et⟩ := h.one_row x hi hu
    obtain ⟨v,hv,gv,b⟩ := fg.2 _ t.property
    refine ⟨v,hv,⟨_,t.property,et,gv⟩,?_⟩
    rintro w _ ⟨s,hs,es,gs⟩
    exact b w (unique hs t.property es et ▸ gs)
  obtain ⟨g,f,gp⟩ := h.function D D p (by unfold p OneRow; zf_form) ex
  refine ⟨g,f,?_⟩
  intro y u v iu
  let t := h.hybrid F x y
  have fy := h.space_iff.mp y.property
  have et : OneRow M x.val i u t.val := by
    intro j w
    rw [h.hybrid_spec F x y j w,ef]
    by_cases e : j = i
    · subst j
      have iw : M.App y.val i w ↔ w = u :=
        ⟨fun a => h.app_unique fy a iu,fun a => a.symm ▸ iu⟩
      simp [iw]
    · by_cases hj : M.E j I
      · simp [hj,e]
      · have no (z : X) : ¬ M.App z.val j w :=
          fun a => hj (h.app_mem (h.space_iff.mp z.property) a).1
        simp [no,e]
  constructor
  · intro uv
    obtain ⟨_,_,s,hs,es,gs⟩ := (gp _ _).mp uv
    exact unique hs t.property es et ▸ gs
  · intro tv
    exact (gp _ _).mpr ⟨(h.app_mem fy iu).2,(h.app_mem fg tv).2,_,t.property,et,tv⟩

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)
local notation "R" => M.El (h.space I h.tape)

theorem row_marginal {b : V} (B : h.ArrayData D q J b)
    (sub : M.Sub J I) (res : M.Restriction a J b)
    (p : V → Prop) (cp : M.FO p)
    (full : A.Prob fun x => ∀ u, M.App x.val i u → p u) :
    B.Prob fun y => ∀ u, M.App y.val i u → p u := by
  obtain ⟨r,fr,er,push⟩ := A.restriction_law B sub res
  obtain ⟨B',eb⟩ := h.sep D p cp
  have test : M.Internal (h.space J D) (fun y => ∀ u, M.App y.val i u → p u) :=
    h.intro_test _ (fun y => ∀ u, M.App y i u → M.E u B') (by zf_form) (fun y =>
      ⟨fun f u a => ((eb u).mp (f u a)).2,
       fun f u a => (eb u).mpr ⟨(h.app_mem (h.space_iff.mp y.property) a).2,f u a⟩⟩)
  refine (B.exact_mass test).mpr (((h.push_iff (h.law_typed B.full) fr.rep).mp
    push _ test).mp ((A.exact_mass (h.map_pull (f:=fr.eval) ⟨r,fr.rep⟩ test)).mp ?_))
  apply h.row_ae_mono full
  intro x ok u iu
  exact ok u (((er _ _ (fr.rep.2 (A.draws.eval x)) i u).mp iu).2)

end ArrayData
end Ops.Model
end IU872.ZF

