import MatchProject
import MatchBlock

/-! The complete projection law and the joint image of all unmarked positions. -/
namespace IU872.ZF
universe u
variable {V : Type u}
namespace Ops.Model
variable {M : Ops V} (h : M.Model) {E J I D q b c a e : V}

include h in
theorem take_identity (sub : M.Sub E J) :
    ∃ r, M.Injects r E J ∧ ∀ i j, M.App r i j ↔ M.E i E ∧ j = i := by
  obtain ⟨r,fr,t⟩ := h.function E J (fun i j => j = i)
    (by zf_form) (fun i hi => ⟨i,sub _ hi,rfl,fun _ _ e => e⟩)
  have eq (i j) : M.App r i j ↔ M.E i E ∧ j = i :=
    (t i j).trans ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,u.2.symm ▸ sub _ u.1,u.2⟩⟩
  exact ⟨r,⟨fr,fun _ _ _ a b => ((eq _ _).mp a).2.symm.trans ((eq _ _).mp b).2⟩,eq⟩

theorem take_map (fe : M.Injects e I J) (X : V) :
    ∃ r, M.IsFun r (h.space J X) (h.space I X) ∧ ∀ y x, M.App r y x → M.Takes e x y := by
  let p := fun y x => M.Takes e x y
  have tot (y) (hy : M.E y (h.space J X)) : ∃ x, M.E x (h.space I X) ∧ p y x ∧
      ∀ z, M.E z (h.space I X) → p y z → z = x := by
    obtain ⟨x,fx,t⟩ := h.take_exists fe (h.space_iff.mp hy)
    exact ⟨x,h.space_iff.mpr fx,t,fun z hz tz => h.take_unique fe (h.space_iff.mp hz) fx tz t⟩
  obtain ⟨r,fr,er⟩ := h.function _ _ p (by unfold p Takes; zf_form) tot
  exact ⟨r,fr,fun _ _ t => ((er _ _).mp t).2.2⟩

namespace ArrayData
variable {h} (B : h.ArrayData D q J b)

/-- The projection reads every event of the internal target powerset. -/
theorem take_law (A : h.ArrayData D q I a) (fe : M.Injects e I J) (par : M.Takes e a b) :
    ∃ r, M.IsFun r (h.space J D) (h.space I D) ∧
      (∀ y x, M.App r y x → M.Takes e x y) ∧
      M.Push (h.space J D) (h.space I D) B.law r A.law := by
  obtain ⟨r,fr,er⟩ := h.take_map fe D
  refine ⟨r,fr,er,(h.push_iff (h.law_typed A.full) fr.rep).mpr ?_⟩
  intro p cp
  have pull := h.map_pull (f := fr.eval) ⟨r,fr.rep⟩ cp
  refine (B.exact_mass pull).symm.trans (Iff.trans ?_ (A.exact_mass cp))
  refine (h.ae_take A.subset B.subset fe (p := fun z => p (A.draws.eval z))
    (q := fun w => p (fr.eval (B.draws.eval w))) ?_).symm
  intro z w zw
  have res := er _ _ (fr.rep.2 (B.draws.eval w))
  have valid := (B.draw_iff _ _).mp (B.draws.rep.2 w)
  have eq : fr.eval (B.draws.eval w) = A.draws.eval z := by
    apply (A.draws.rep.iff_app z _).mp
    refine (A.draw_iff _ _).mpr ⟨h.space_iff.mp z.property,
      h.space_iff.mp (fr.eval (B.draws.eval w)).property,?_⟩
    intro i hi x y u ax zy du
    obtain ⟨j,hj,ij,_⟩ := fe.1.2 _ hi
    exact valid.2.2 _ hj _ _ _ ((par _ _ ij _).mp ax)
      ((zw _ _ ij _).mp zy) ((res _ _ ij _).mp du)
  rw [eq]

theorem restriction_law (C : h.ArrayData D q E c) (sub : M.Sub E J) (res : M.Restriction b E c) :
    ∃ r, M.IsFun r (h.space J D) (h.space E D) ∧
      (∀ y x, M.App r y x → M.Restriction y E x) ∧
      M.Push (h.space J D) (h.space E D) B.law r C.law := by
  obtain ⟨e,fe,eq⟩ := h.take_identity sub
  have t : M.Takes e c b := by
    intro i j ij v
    obtain ⟨hi,eij⟩ := (eq _ _).mp ij
    subst j
    exact (res i v).trans (and_iff_right hi)
  obtain ⟨r,fr,er,pr⟩ := B.take_law C fe t
  refine ⟨r,fr,?_,pr⟩
  intro y x yx i v
  have fx := h.space_iff.mp (h.app_mem fr yx).2
  have read (hi : M.E i E) := er _ _ yx i i ((eq _ _).mpr ⟨hi,rfl⟩) v
  exact ⟨fun a => ⟨(h.app_mem fx a).1,(read (h.app_mem fx a).1).mp a⟩,
    fun a => (read a.1).mpr a.2⟩

end ArrayData
end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {D q I a J b S U T f E K L : V}

/-- Taking all empty columns at once. The same map from S works for every
test of the entire restricted array. No decision hypothesis on the draw. -/
theorem match_empty_image (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (d : z.model.Degrees D q L) (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (pf : z.ops.Push (z.model.prod S (z.model.space I D)) (z.model.space J D) T f B.law)
    (block : z.ops.EmptyBlock J K E)
    (typ : z.ops.Mass S U (fun s => ∀ j : z.ops.El J, A.Pattern L K f s.val j.val)) :
    ∃ c W, z.ops.Restriction b E c ∧ z.ops.IsFun c E z.model.tape ∧
      z.model.Sample D q E c W ∧ z.ops.RK S (z.model.space E D) U W := by
  have sub : z.ops.Sub E J := fun j hj => ((block j).mp hj).1
  obtain ⟨_,c,_,res,⟨C⟩⟩ := B.restriction_data z.rounds d.cover sub
  obtain ⟨r,fr,er,pr⟩ := B.restriction_law C sub res
  obtain ⟨Z,hz,zp⟩ := typ
  refine ⟨c,C.law,res,C.param,C.sample,z.match_block_on A B u t ff pf sub fr er pr hz ?_⟩
  intro s hs j
  obtain ⟨hj,empty⟩ := (block _).mp j.property
  exact ((zp.2 s).mp hs ⟨j.val,hj⟩).2.2 empty

end ZFAD
end IU872.ZF
