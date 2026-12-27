import MarkGraph
import MarkUnion
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

/-- A countable fiber is witnessed by an actual set and an actual
injection into this model's naturals. -/
def ThinOn (C R : V) := ∀ y, M.E y h.tape →
  ∃ S, M.Countable S ∧ ∀ x, M.E x S ↔ M.E x C ∧ M.App R x y

def CommonThin (W R : V) := ∃ C, M.Sub C W ∧ h.TapeFull (fun x => M.E x C) ∧ h.ThinOn C R

include h in
theorem mark_count_sub (ab : M.Sub A B) (c : M.Countable B) : M.Countable A := by
  obtain ⟨e,f,inj⟩ := c
  obtain ⟨g,hg,t,_⟩ := h.restrict_list f ab
  exact ⟨_,hg,fun x y n a b => inj _ _ _ ((t _ _).mp a).2 ((t _ _).mp b).2⟩

theorem mark_count_prod (c : M.Countable C) : M.Countable (h.prod C M.N) := by
  obtain ⟨e,f,inj⟩ := c
  let p := fun z n => ∃ x i j, z = M.op x i ∧ M.App e x j ∧ M.Enc h.pairTable j i n
  obtain ⟨g,hg,q⟩ := h.least_map (h.prod C M.N) p (by unfold p Enc; zf_form) (by
    intro z hz
    obtain ⟨x,i,hx,hi,rfl⟩ := h.prod_iff.mp hz
    obtain ⟨j,hj,xj,_⟩ := f.2 _ hx
    obtain ⟨n,hn,a,_⟩ := h.pair_table_total hj hi
    exact ⟨n,hn,x,i,j,rfl,xj,a⟩)
  refine ⟨g,hg,?_⟩
  intro x y n a b
  obtain ⟨u,i,j,rfl,uj,s⟩ := (q _ _ a).1
  obtain ⟨v,l,m,rfl,vm,t⟩ := (q _ _ b).1
  obtain ⟨rfl,rfl⟩ := h.enc_inj s t
  rw [inj _ _ _ uj vm]

theorem mark_degree_count (d : h.Degrees D q L) (hv : M.E v D) : M.Countable v := by
  obtain ⟨w,fw,ls⟩ := h.class_list d hv
  obtain ⟨a,fa,e⟩ := h.least_map v (fun x i => M.App w i x) (by zf_form) (by
    intro x hx
    obtain ⟨i,ix⟩ := (ls _).mp hx
    exact ⟨_,(h.app_mem fw ix).1,ix⟩)
  exact ⟨_,fa,fun x y i xi yi => h.app_unique fw (e _ _ xi).1 (e _ _ yi).1⟩

/- Project a countable set of marked pairs to its first coordinate,
without selecting a row externally. -/
include h in
theorem mark_project_count (c : M.Countable B)
    (sub : ∀ x, M.E x A → ∃ i, M.E (M.op x i) B) : M.Countable A := by
  obtain ⟨e,f,inj⟩ := c
  obtain ⟨g,hg,k⟩ := h.least_map A (fun x n => ∃ i, M.App e (M.op x i) n) (by zf_form) (by
    intro x hx
    obtain ⟨i,hi⟩ := sub x hx
    obtain ⟨n,hn,p,_⟩ := f.2 _ hi
    exact ⟨n,hn,i,p⟩)
  refine ⟨_,hg,?_⟩
  intro x y n a b
  obtain ⟨i,ei⟩ := (k _ _ a).1
  obtain ⟨j,ej⟩ := (k _ _ b).1
  exact (h.op_inj.mp (inj _ _ _ ei ej)).1

theorem thin_of_marked (d : h.Degrees D q L) (s : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (a : h.Representative D q L b f g W R)
    (t : h.ThinOn (h.prod C M.N) P) : h.ThinOn C R := by
  intro y hy
  obtain ⟨B,c,k⟩ := t y hy
  obtain ⟨A,m⟩ := h.sep C (fun x => M.App R x y) (by zf_form)
  refine ⟨A,h.mark_project_count c ?_,m⟩
  intro x hx
  obtain ⟨xc,xy⟩ := (m x).mp hx
  obtain ⟨i,ei⟩ := (h.mark_class d s p a xy).mpr ⟨hy,h.turing_refl _,h.turing_refl _⟩
  exact ⟨i,(k _).mpr ⟨h.op_mem.mpr ⟨xc,((p.exact_row _ _ _).mp ei).2.1⟩,ei⟩⟩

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

/-- All marks, on exactly the same input set C as the representative.
The implication to the right uses internal real choice for the union of
the fibers over the one output degree. -/
theorem marked_thin_iff (d : z.model.Degrees D q L)
    (s : z.model.SingleReading D q L b f g W F)
    (p : z.model.Marked W F P) (a : z.model.Representative D q L b f g W R)
    (cw : z.ops.Sub C W) :
    z.model.ThinOn C R ↔ z.model.ThinOn (z.model.prod C z.ops.N) P := by
  let M := z.ops
  let h := z.model
  refine ⟨?_,h.thin_of_marked d s p a⟩
  intro thin y hy
  obtain ⟨v,hv,yv,_⟩ := d.cover.1.2 _ hy
  obtain ⟨A,ae⟩ := h.sep C (fun x => ∃ i, M.App P (M.op x i) y) (by zf_form)
  have aw : M.Sub A W := fun x hx => cw x ((ae _).mp hx).1
  have tape : M.Sub A h.tape := fun x hx => a.regular.sub _ (aw x hx)
  have toV (x r) (hx : E x A) (xr : M.App R x r) : E r v := by
    obtain ⟨l,u⟩ := ((h.mark_class d s p a xr).mp ((ae _).mp hx).2).2
    exact (((d.classes _ _).mp yv).2 _).mpr ⟨(h.app_mem a.regular.ff xr).2,u,l⟩
  obtain ⟨G,fg,eg⟩ := h.function A v (fun x r => M.App R x r) (by zf_form) (by
    intro x hx
    obtain ⟨r,_,xr,un⟩ := a.regular.ff.2 _ (aw _ hx)
    exact ⟨r,toV x r hx xr,xr,fun t _ xt => un _ xt⟩)
  have ca : M.Countable A := by
    apply z.mark_fiber_union tape (h.mark_degree_count d hv) fg
    intro r hr
    have ht := ((((d.classes _ _).mp yv).2 _).mp hr).1
    obtain ⟨X,cx,ex⟩ := thin r ht
    obtain ⟨B,be⟩ := h.sep A (fun x => M.App G x r) (by zf_form)
    refine ⟨B,h.mark_count_sub (B := X) ?_ cx,be⟩
    intro x hx
    obtain ⟨xa,xg⟩ := (be _).mp hx
    exact (ex _).mpr ⟨((ae _).mp xa).1,((eg _ _).mp xg).2.2⟩
  obtain ⟨S,se⟩ := h.sep (h.prod C M.N) (fun x => M.App P x y) (by zf_form)
  refine ⟨S,h.mark_count_sub ?_ (h.mark_count_prod ca),se⟩
  intro t ht
  obtain ⟨tc,ty⟩ := (se _).mp ht
  obtain ⟨x,i,xc,hi,rfl⟩ := h.prod_iff.mp tc
  exact h.op_mem.mpr ⟨(ae _).mpr ⟨xc,i,ty⟩,hi⟩

theorem conull_marked_iff (d : z.model.Degrees D q L)
    (s : z.model.SingleReading D q L b f g W F)
    (p : z.model.Marked W F P) (a : z.model.Representative D q L b f g W R) :
    z.model.CommonThin W R ↔ ∃ C, z.ops.Sub C W ∧
      z.model.TapeFull (fun x => E x C) ∧ z.model.ThinOn (z.model.prod C z.ops.N) P := by
  constructor
  · rintro ⟨C,c,u,v⟩
    exact ⟨C,c,u,(z.marked_thin_iff d s p a c).mp v⟩
  · rintro ⟨C,c,u,v⟩
    exact ⟨C,c,u,(z.marked_thin_iff d s p a c).mpr v⟩

end
end IU872.ZF.ZFAD
