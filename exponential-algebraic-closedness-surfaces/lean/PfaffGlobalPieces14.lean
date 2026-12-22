module
public import PfaffSpatialPieces14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Capture14
open Geo Uniform.Tame14
variable {I J : Type} {n m : ℕ}
theorem level_sign (e : Bool) (x y : ℝ) : sgn3 (level e x y)=sgn3 (y-value e x) := by
  cases e
  · rfl
  have h : level true x y=(y-Real.exp x)*Real.exp (-x) := by
    simp only [level,ite_true,sub_mul,Real.exp_neg,mul_inv_cancel₀ (Real.exp_ne_zero x)]
  rw [h]
  have pos := Real.exp_pos (-x)
  change sgn3 ((y-Real.exp x)*Real.exp (-x))=sgn3 (y-Real.exp x)
  by_cases neg : y-Real.exp x < 0
  · simp [sgn3,neg,mul_neg_of_neg_of_pos neg pos]
  by_cases eq : y-Real.exp x=0
  · simp [eq]
  have gt : 0<y-Real.exp x := lt_of_le_of_ne (le_of_not_gt neg) (Ne.symm eq)
  have prod : 0<(y-Real.exp x)*Real.exp (-x) := mul_pos gt pos
  simp [sgn3,neg,eq,not_lt_of_ge prod.le,ne_of_gt prod]

def component {Z : Type} [TopologicalSpace Z] (V : Set Z) (C : Set Z) :=
  ∃z∈V,C=connectedComponentIn V z

theorem cover_of_components {Z : Type} [TopologicalSpace Z] {V : Set Z} {k : ℕ}
    (h : Size (component V) k) : PieceCover k V := by
  classical
  let S := (finiteOfSize h).toFinset
  have num : S.card≤k := h S (fun _ hs=>(finiteOfSize h).mem_toFinset.mp hs)
  let e := Fintype.equivFin (↥S)
  have N : Fintype.card (↥S)≤k := by simpa using num
  let f (j:Fin k) : Set Z := if h:j.val < Fintype.card (↥S) then (e.symm ⟨j.val,h⟩).val else ∅
  refine ⟨f,fun j=>?_,?_⟩
  · unfold f;split
    · obtain ⟨z,h,e⟩ := (finiteOfSize h).mem_toFinset.mp (e.symm _).property
      rw [e];exact isPreconnected_connectedComponentIn
    exact isPreconnected_empty
  ext z;constructor
  · intro hz
    let C : ↥S := ⟨connectedComponentIn V z,(finiteOfSize h).mem_toFinset.mpr ⟨z,hz,rfl⟩⟩
    apply mem_iUnion.mpr
    refine ⟨(e C).castLE N,?_⟩
    change z∈f ((e C).castLE N)
    dsimp only [f,Fin.val_castLE]
    rw [dite_eq_left (e C).isLt]
    change z∈(e.symm (e C)).val
    rw [e.symm_apply_apply]
    exact mem_connectedComponentIn hz
  intro hz;obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  unfold f at hj;split at hj
  · obtain ⟨w,hw,e⟩ := (finiteOfSize h).mem_toFinset.mp (e.symm _).property
    exact connectedComponentIn_subset V w (e ▸ hj)
  exact hj.elim

/-- Global finite spatial decomposition with actual connected components; the
output may be any semialgebraic vector map, not necessarily continuous, and
the input/output/parameter variables may all be unbounded. -/
theorem global_pieces [Fintype I] [Fintype J] (E : J→Bool)
    {X Y : J→(I→ℝ)→Space n→ℝ} (hx : ∀j,SliceGraph false (X j)) (hy : ∀j,SliceGraph false (Y j))
    {g : (I→ℝ)→Space n→Space m} (hg : ∀j,SliceGraph false (fun x v=>g x v j))
    {D : (I→ℝ)→Set (Space n)} (hD : Format false D) :
    ∃K,∀x,DimLE 1 (D x) → ∀A,Size (component (spatial E X Y g D x A)) K ∧
      PieceCover K (spatial E X Y g D x A) := by
  classical
  let G (d : Option I→ℝ) (w : Space n) := g (d∘some) (blast d w)
  obtain ⟨K,H⟩ := box_pieces E (fun j=>stretch_form (hx j)) (fun j=>stretch_form (hy j)) (g:=G)
    (fun i=>stretch_form (g:=fun x v=>g x v i) (hg i)) (partD_form hD)
  refine ⟨K,fun x dim A=>?_⟩
  let W := spatial E X Y g D x A
  suffices h : Size (component W) K from ⟨h,cover_of_components h⟩
  intro s hs
  have pick (C:↥s) := hs C.val C.property
  choose y hy comp using pick
  choose v incl ev using hy
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun u : ↥s × Fin n=>|v u.1 u.2|)
  let R := max 1 B
  let d := Exact14.field x R
  have pos : 0<R := zero_lt_one.trans_le (le_max_left ..)
  have cancel (w : Space n) : blast d (fun j=>w j/R)=w := by funext j;change w j/R*R=w j;field_simp
  have same : partD D d=Geo.normalized R (D x) := by
    ext w;change (inBox w ∧ _∈D x) ↔ inBox w ∧ (R=0→_) ∧ (R≠0→_)
    exact ⟨fun h=>⟨h.1,fun e=>(pos.ne' e).elim,fun _=>h.2⟩,fun h=>⟨h.1,h.2.2 pos.ne'⟩⟩
  let V := spatial E (fun j=>stretch (X j)) (fun j=>stretch (Y j)) G (partD D) d A
  have cover : PieceCover K V := H d (same.symm ▸ dim_normalized dim R) (fun _ h=>h.1) A
  have sub : V⊆W := by
    rintro z ⟨w,hw,rfl⟩;exact ⟨blast d w,⟨hw.1.2,hw.2⟩,rfl⟩
  apply components_bound cover sub s
  intro C hc
  let j : ↥s := ⟨C,hc⟩
  let w : Space n := fun i=>v j i/R
  have box : inBox w := fun i=>by
    change |v j i/R|≤1;rw [abs_div,abs_of_pos pos,div_le_one pos]
    exact (hB (mem_range_self (⟨j,i⟩:↥s × Fin n))).trans (le_max_right ..)
  have eq : blast d w=v j := cancel _
  refine ⟨y j,⟨w,⟨⟨box,?_⟩,?_⟩,?_⟩,comp j⟩
  · change blast d w∈D x;rw [eq];exact (incl j).1
  · change A (signs E X Y x (blast d w));rw [eq];exact (incl j).2
  change g x (blast d w)=y j;rw [eq];exact ev j
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
