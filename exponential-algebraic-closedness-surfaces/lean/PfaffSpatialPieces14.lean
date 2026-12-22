module
public import PfaffCurvePieces14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Capture14
open Geo Uniform.Tame14
variable {I J : Type} {n m : ℕ}

theorem pieces_join {H A : Type} [TopologicalSpace A] [Fintype H] {k : H→ℕ}
    {S : Set A} {T : H→Set A} (piece : ∀j,PieceCover (k j) (T j)) (eq : S=⋃j,T j) :
    PieceCover (Fintype.card (Σj,Fin (k j))) S := by
  choose f ok allP using piece
  let e := Fintype.equivFin (Σj,Fin (k j))
  refine ⟨fun j=>f (e.symm j).1 (e.symm j).2,fun j=>ok _ _,?_⟩
  rw [eq]
  ext z;constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((allP i) ▸ hi)
    exact mem_iUnion.mpr ⟨e ⟨i,j⟩,by rw [e.symm_apply_apply];exact hj⟩
  intro hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨(e.symm i).1,(allP _).symm ▸ mem_iUnion.mpr ⟨_,hi⟩⟩

def signs (E : J→Bool) (X Y : J→(I→ℝ)→Space n→ℝ) (x : I→ℝ) (v : Space n) : J→Fin 3 :=
  fun j=>sgn3 (level (E j) (X j x v) (Y j x v))
def spatial (E : J→Bool) (X Y : J→(I→ℝ)→Space n→ℝ) (g : (I→ℝ)→Space n→Space m)
    (D : (I→ℝ)→Set (Space n)) x (A : (J→Fin 3)→Prop) :=
  g x '' {v∈D x | A (signs E X Y x v)}
theorem box_pieces [Fintype I] [Fintype J] (E : J→Bool)
    {X Y : J→(I→ℝ)→Space n→ℝ} (hx : ∀j,SliceGraph false (X j)) (hy : ∀j,SliceGraph false (Y j))
    {g : (I→ℝ)→Space n→Space m} (hg : ∀j,SliceGraph false (fun x v=>g x v j))
    {D : (I→ℝ)→Set (Space n)} (hD : Format false D) :
    ∃K,∀x,DimLE 1 (D x) → (∀v∈D x,inBox v) → ∀A,PieceCover K (spatial E X Y g D x A) := by
  classical
  obtain ⟨L,f,hf,hA,cov⟩ := intrinsic_exact scalar_false (by intro ee;cases ee) hD (p:=1) (by decide)
  let walk (i : Fin L) x t := f i x (clock1 t)
  let act (i : Fin L) x t := clock1 t ∈ activeImage D (f i) x
  have af (i) : Uniform.Test false (act i) := fun x t => evalFormat (hA i) x (clock1_form t)
  have wf (i) {v : (I→ℝ)→Space n→ℝ} (h : SliceGraph false v) : MapR false (fun x t=>v x (walk i x t)) :=
    fun x t z => comp_graph (hf i) h x (clock1_form t) z
  let T i x A := accepted (fun t=>g x (walk i x t)) (fun j t=>level (E j) (X j x (walk i x t)) (Y j x (walk i x t))) (act i x) A
  have each (i : Fin L) : ∃k,∀x A,PieceCover k (T i x A) :=
    curve_pieces scalar_false E (fun j=>wf i (hx j)) (fun j=>wf i (hy j)) (fun j=>wf i (v:=fun x v=>g x v j) (hg j)) (af i)
  choose k h using each
  refine ⟨_,fun x dim box A=>pieces_join (fun i=>h i x A) ?_⟩
  ext z;constructor
  · rintro ⟨w,⟨hw,ha⟩,rfl⟩
    obtain ⟨i,v,hv,ev⟩ := mem_iUnion.mp ((cov x dim) ▸ (show w∈{w∈D x|inBox w} from ⟨hw,box w hw⟩))
    obtain ⟨t,ht,et⟩ := clock1_onto hv.1
    have ew : walk i x t=w := by simpa only [walk,et] using ev
    apply mem_iUnion.mpr
    exact ⟨i,t,ht,by simpa only [act,et] using hv,show A (signs E X Y x (walk i x t)) from ew.symm ▸ ha,congrArg (g x) ew⟩
  intro h;obtain ⟨i,t,ht,act,acc,eq⟩ := mem_iUnion.mp h
  exact ⟨walk i x t,⟨act.2.2,acc⟩,eq⟩

/-- Every finite separated set in a boundedly-many-piece subdomain has at
most K representatives of the connected components of the larger true set. -/
theorem components_bound {Z : Type} [TopologicalSpace Z] {V W : Set Z} {k : ℕ}
    (h : PieceCover k V) (sub : V⊆W) : Size (fun C => ∃z∈V,C=connectedComponentIn W z) k := by
  classical
  obtain ⟨f,cf,allV⟩ := h
  have inc (i : Fin k) : f i ⊆ W := (allV ▸ subset_iUnion f i : f i ⊆ V).trans sub
  have cap : Size (fun C=>∃z∈V,C=connectedComponentIn W z) (Fintype.card (Fin k)*1) := by
    apply Size.cover (fun i C=>∃z∈f i,C=connectedComponentIn W z)
    · rintro C ⟨z,hz,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (allV ▸ hz)
      exact ⟨i,z,hi,rfl⟩
    intro i;apply Size.singleton
    rintro C B ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact connectedComponentIn_eq ((cf i).subset_connectedComponentIn hz (inc i) hw)
  simpa using cap
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
