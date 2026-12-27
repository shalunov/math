import RowHybrid

/-! Projection and hybridization use the existing draw, including its
parameter tapes. These equivalences apply to the complete array event. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

theorem row_project (si : M.Sub I M.N) (sub : M.Sub F I)
    {p : M.El (h.space F h.tape) → Prop} {r : M.El (h.space I h.tape) → Prop}
    (eq : ∀ x y, M.Sub x.val y.val → (p x ↔ r y)) :
    M.AE F (h.space F h.tape) p ↔ M.AE I (h.space I h.tape) r := by
  obtain ⟨e,ie,te⟩ := h.take_identity sub
  refine h.ae_take (fun _ hi => si _ (sub _ hi)) si ie ?_
  intro x y xy
  apply eq
  intro t ht
  obtain ⟨i,v,hi,_,rfl⟩ := (h.space_iff.mp x.property).1 _ ht
  exact (xy i i ((te _ _).mpr ⟨hi,rfl⟩) _).mp ht

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)
local notation "R" => M.El (h.space I h.tape)

theorem row_shared (cover : M.Cover q h.tape D) (u w : R)
    {p : V} (fp : M.IsFun p F h.tape) (pu : M.Sub p u.val) (pw : M.Sub p w.val)
    (hi : M.E i I) (hf : M.E i F) (v : V) :
    M.App (A.draws.eval w).val i v ↔ M.App (A.draws.eval u).val i v := by
  obtain ⟨_,fu,du⟩ := (A.draw_iff _ _).mp (A.draws.rep.2 u)
  obtain ⟨_,fw,dw⟩ := (A.draw_iff _ _).mp (A.draws.rep.2 w)
  obtain ⟨b,hb,ab,_⟩ := A.param.2 _ hi
  obtain ⟨t,ht,pt,_⟩ := fp.2 _ hf
  obtain ⟨l,_,il,_⟩ := fu.2 _ hi
  obtain ⟨k,_,ik,_⟩ := fw.2 _ hi
  obtain ⟨r,fr,qr⟩ := du _ hi _ _ _ ab (pu _ pt) il
  obtain ⟨s,fs,qs⟩ := dw _ hi _ _ _ ab (pw _ pt) ik
  obtain ⟨_,_,_,un⟩ := h.draw_coordinate cover hb ht
  have e := (un _ _ fr qr).trans (un _ _ fs qs).symm
  subst k
  exact ⟨fun a => h.app_unique fw ik a ▸ il,fun a => h.app_unique fu il a ▸ ik⟩

theorem row_section (cover : M.Cover q h.tape D)
    (sub : M.Sub F I) (diff : M.Diff I F H) (u : R)
    (t : M.El (h.space F h.tape)) (tu : M.Sub t.val u.val) (p : X → Prop) :
    (M.AE H (h.space H h.tape) fun y =>
      ∀ w : R, M.Sub t.val w.val → M.Sub y.val w.val → p (A.draws.eval w)) ↔
      A.Prob fun y => p (h.hybrid F (A.draws.eval u) y) := by
  have sh : M.Sub H I := fun _ e => ((diff _).mp e).1
  apply h.row_project A.subset sh
  intro y z yz
  have eq (w : R) (tw : M.Sub t.val w.val) (yw : M.Sub y.val w.val) :
      A.draws.eval w = h.hybrid F (A.draws.eval u) (A.draws.eval z) := by
    apply (h.hybrid_eq _ _ _ _).mp
    intro i v
    by_cases hi : M.E i I
    · by_cases e : M.E i F
      · simpa [e] using A.row_shared cover u w (h.space_iff.mp t.property) tu tw hi e v
      · simpa [e] using A.row_shared cover z w (h.space_iff.mp y.property) yz yw hi
          ((diff i).mpr ⟨hi,e⟩) v
    · have no (x : X) : ¬ M.App x.val i v :=
        fun a => hi (h.app_mem (h.space_iff.mp x.property) a).1
      simp [no]
  constructor
  · intro ok
    obtain ⟨w,fw,tw,yw⟩ := h.dyadic_patch sub diff
      (h.space_iff.mp t.property) (h.space_iff.mp y.property)
    let W : R := ⟨w,h.space_iff.mpr fw⟩
    exact eq W tw yw ▸ ok W tw yw
  · intro ok w tw yw
    rw [eq w tw yw]
    exact ok

end ArrayData
end Ops.Model

namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => z.ops.El (z.model.space I D)
local notation "R" => z.ops.El (z.model.space I z.model.tape)

theorem row_mix_iff (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (sub : z.ops.Sub F I) {p : X → Prop} (cp : z.ops.Internal _ p) :
    A.Prob p ↔ A.Prob (fun x => A.Prob fun y => p (z.model.hybrid F x y)) := by
  obtain ⟨H,diff⟩ := z.model.sep I (fun i => ¬ E i F) (by zf_form)
  refine (z.fiber_split_iff A (z.array_zero_one d A) sub diff cp).trans ?_
  exact z.model.row_project A.subset sub fun t u tu => A.row_section d.cover sub diff u t tu p

end ZFAD
end IU872.ZF

