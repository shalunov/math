import MarkFiber
import MarkIndex
import MarkSpill
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

/-- Select a single common base observation without losing any row. -/
theorem mark_zero (d : h.Degrees D q L) (s : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) :
    ∃ R, h.Representative D q L b f g W R ∧
      ∀ x y, M.App R x y ↔ M.App P (M.op x M.zero) y := by
  obtain ⟨R,a,c⟩ := h.mark_representative d s h.ind.1
  have e (x y) (xy : M.App R x y) : M.App P (M.op x M.zero) y := by
    obtain ⟨hx,hy⟩ := h.app_mem a.regular.ff xy
    exact (p.exact_row _ _ _).mpr ⟨hx,h.ind.1,hy,c _ _ xy⟩
  refine ⟨R,a,fun x y => ⟨e x y,?_⟩⟩
  intro ay
  obtain ⟨u,_,xu,_⟩ := a.regular.ff.2 _ ((p.exact_row _ _ _).mp ay).1
  exact h.app_unique p.ff (e x u xu) ay ▸ xu

theorem thin_tagged (p : h.TaggedRoster W P H)
    (thin : h.ThinOn (h.prod C M.N) P) : h.ThinOn (h.prod C M.N) H := by
  intro y hy
  obtain ⟨A,e⟩ := h.sep (h.prod C M.N) (fun x => M.App H x y) (by zf_form)
  refine ⟨A,?_,e⟩
  by_cases ex : ∃ z, M.E z A
  · obtain ⟨z,hz⟩ := ex
    obtain ⟨hz,zy⟩ := (e _).mp hz
    obtain ⟨x,i,_,_,rfl⟩ := h.prod_iff.mp hz
    obtain ⟨u,_,a⟩ := (p.at_pair _ _ _).mp zy
    obtain ⟨B,c,be⟩ := thin _ a.1
    apply h.mark_count_sub _ c
    intro t ht
    obtain ⟨tc,ty⟩ := (e _).mp ht
    obtain ⟨v,j,_,_,rfl⟩ := h.prod_iff.mp tc
    obtain ⟨w,tw,r⟩ := (p.at_pair _ _ _).mp ty
    obtain ⟨rfl,rfl⟩ := h.mark_record_inj a r
    exact (be _).mpr ⟨tc,tw⟩
  · exact h.sub_count (fun z hz => (ex ⟨z,hz⟩).elim)

theorem thin_zero_of_tagged (p : h.TaggedRoster W P H)
    (r : ∀ x y, M.App R x y ↔ M.App P (M.op x M.zero) y)
    (thin : h.ThinOn (h.prod C M.N) H) : h.ThinOn C R := by
  intro u hu
  obtain ⟨y,a⟩ := h.mark_record_exists h.ind.1 hu
  obtain ⟨B,c,be⟩ := thin _ a.2.1
  obtain ⟨A,ae⟩ := h.sep C (fun x => M.App R x u) (by zf_form)
  refine ⟨A,h.mark_project_count c ?_,ae⟩
  intro x hx
  obtain ⟨xc,xu⟩ := (ae x).mp hx
  exact ⟨_,(be _).mpr ⟨h.op_mem.mpr ⟨xc,h.ind.1⟩,
    (p.at_pair _ _ _).mpr ⟨_,(r _ _).mp xu,a⟩⟩⟩

/-- Failure on one common conull domain supplies an actual uncountable
fiber in every such domain. The whole untagged image, as a set of tapes,
is constant on that fiber. -/
theorem mark_fat (d : h.Degrees D q L) (s : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (a : h.Representative D q L b f g W R)
    (no : ¬ h.CommonThin W R) (cw : M.Sub C W) (full : h.TapeFull (fun x => M.E x C)) :
    ∃ y A, M.E y h.tape ∧ ¬ M.Countable A ∧
      (∀ x, M.E x A ↔ M.E x C ∧ M.App R x y) ∧
      ∀ x, M.E x A → ∀ v, (∃ i, M.App P (M.op x i) v) ↔
        M.E v h.tape ∧ h.SameDegree y v := by
  apply Classical.byContradiction
  intro bad
  refine no ⟨C,cw,full,?_⟩
  intro y hy
  obtain ⟨A,e⟩ := h.sep C (fun x => M.App R x y) (by zf_form)
  refine ⟨A,Classical.byContradiction fun t => ?_,e⟩
  exact bad ⟨y,A,hy,t,e,fun _ hx _ => h.mark_class d s p a ((e _).mp hx).2⟩

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
open Ops.Model
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y t r u v w s p e : V}

/-- The zero row, the full family of marked representatives, and the
tagged records have countable fibers on exactly the same good sets. -/
theorem mark_thin_equiv (d : z.model.Degrees D q L)
    (s : z.model.SingleReading D q L b f g W F)
    (p : z.model.Marked W F P) (q' : z.model.TaggedRoster W P H)
    (a : z.model.Representative D q L b f g W R)
    (r : ∀ x y, z.ops.App R x y ↔ z.ops.App P (z.ops.op x z.ops.zero) y)
    (cw : z.ops.Sub C W) :
    (z.model.ThinOn C R ↔ z.model.ThinOn (z.model.prod C z.ops.N) P) ∧
    (z.model.ThinOn C R ↔ z.model.ThinOn (z.model.prod C z.ops.N) H) := by
  have e := z.marked_thin_iff d s p a cw
  exact ⟨e,fun t => z.model.thin_tagged q' (e.mp t),z.model.thin_zero_of_tagged q' r⟩

end
end IU872.ZF.ZFAD
