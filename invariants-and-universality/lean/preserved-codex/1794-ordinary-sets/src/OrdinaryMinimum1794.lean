import OrdinaryRows1794

/-! Simultaneous upper bound and omission for every shorter array
in the ordinary extension. All products and projections use ground keys. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


theorem axis_mem (I : Type u) (x : SetObj.{u}) :
    x ∈ axisSet M I ↔ ∃ i : I, Has M i ∧ x.Equiv (key M i) := old_mem _ _

variable [Nontrivial I] {X : I → Type u}

structure Exact (U : SetObj.{u}) (θ : Cardinal.{u}) (v : View M X κ) : Prop where
  positions : ∀ x, x ∈ axisSet M I ↔ ∃ i : I, x.Equiv (key M i)
  axes : ∀ i, SetAtMost U (axisSet M (X i)) (segment M θ)
  points : ∀ z, z ∈ axisSet M (sites X) ↔
    ∃ x : Tuple (Axes X M), z.Equiv (key M (coord X (forget X x)))
  faces : ∀ z, z ∈ axisSet M (TaggedFace X) ↔
    ∃ a : TaggedFace (Axes X M), z.Equiv (key M (forgetFace X a))
  arguments : FullFunctions U (axisSet M I) (segment M κ) v.args
  decoderSet : FullFunctions U v.args v.reals v.rules
  tableSet : FullFunctions U (axisSet M (sites X)) v.reals v.outputs
  labelSet : FullFunctions U (axisSet M (TaggedFace X)) (segment M κ) v.assignments
  families : FullSubsets U v.rules v.catalogue
  lists : ∀ J ∈ U, ∃ L ∈ U, FullFunctions U J v.rules L
  upper : v.Arrays U (segment M (2 ^ κ)) ∧ v.Families U (segment M (2 ^ κ))
  lower : ∀ J ∈ segment M (2 ^ κ), ¬v.Arrays U J ∧ ¬v.Families U J ∧
    ∀ W ∈ U, SetFunction J v.rules W → ∃ A ∈ v.outputs, ¬v.Row J W A

variable {e : Presentation P B} {H : FilterOn M P} {m : Interpretation G κ θ}
namespace Link
variable (l : Link e H m)
include l
variable (d : Domains G κ X)
include d

omit l in
theorem points (z : SetObj.{u}) : z ∈ axisSet M (sites X) ↔
    ∃ x : Tuple (Axes X M), z.Equiv (key M (coord X (forget X x))) := by
  rw [axis_mem]
  constructor
  · rintro ⟨⟨⟨⟩,x⟩,hx,ez⟩
    exact ⟨fun i => ⟨x i,(d.closed.tuple _).mp (d.fromPoint _ hx) i⟩,ez⟩
  · rintro ⟨x,ez⟩
    exact ⟨_,d.point (forget X x) ((d.closed.tuple _).mpr fun i => (x i).property),ez⟩

omit l in
theorem faces (h : FaceClosed M X) (z : SetObj.{u}) : z ∈ axisSet M (TaggedFace X) ↔
    ∃ a : TaggedFace (Axes X M), z.Equiv (key M (forgetFace X a)) := by
  rw [axis_mem]
  constructor
  · rintro ⟨⟨i,a⟩,ha,ez⟩
    exact ⟨⟨i,fun j => ⟨a j,h _ ha j⟩⟩,ez⟩
  · rintro ⟨a,ez⟩
    exact ⟨_,d.closed.face a,ez⟩

theorem lists (J : SetObj.{u}) (hj : J ∈ extension H) :
    ∃ L ∈ extension H, FullFunctions (extension H) J (view e H X κ).rules L := by
  obtain ⟨j,ho,ej⟩ := (l.toChart.range l.code l.read l.faithful _).mp hj
  refine ⟨_,l.toChart.eval_in l.code (m.laws.funs _ ho _ d.frame.decoderOwn).1,?_⟩
  simpa only [FullFunctions,SetFunction,PSet.Mem.congr_right ej] using!
    l.funSpace ho d.frame.decoderOwn

theorem exact (h : d.Exact m.model.founded m.model.omega m.Q m.T) :
    Exact (extension H) θ (view e H X κ) := by
  have u := @PSet.Mem.congr_right _ _ l.same
  have k := @PSet.Mem.congr_right _ _ (l.oldOrd m.k)
  have t := @PSet.Mem.congr_right _ _ (l.oldOrd m.t)
  have q := @PSet.Mem.congr_right _ _ (l.oldOrd m.q)
  have a := @PSet.Mem.congr_right _ _ (l.toChart.evaluated d.frame.inputOwn)
  have r := @PSet.Mem.congr_right _ _ (l.toChart.evaluated d.frame.c)
  have b := @PSet.Mem.congr_right _ _ (l.toChart.evaluated d.frame.decoderOwn)
  refine ⟨?_,?_,points d,faces d h.faceDomain,?_,?_,?_,?_,l.subsets d.frame.decoderOwn,
    l.lists d,?_,?_⟩
  · intro x
    rw [axis_mem]
    exact exists_congr fun i => and_iff_right (d.frame.all i)
  · intro i
    simpa only [SetAtMost,u,t,PSet.Mem.congr_right (l.oldAxis (d.axes i))] using! h.axes i
  · simpa only [FullFunctions,SetFunction,view,u,a,k,
      PSet.Mem.congr_right (l.oldAxis d.frame.index)] using! h.arguments
  · simpa only [FullFunctions,SetFunction,view,u,a,r,b] using! h.decoderSet
  · simpa only [FullFunctions,SetFunction,view,u,r,PSet.Mem.congr_right (l.oldAxis d.site),
      PSet.Mem.congr_right (l.toChart.evaluated d.tableOwn)] using! h.tableSet
  · simpa only [FullFunctions,SetFunction,view,u,k,PSet.Mem.congr_right (l.oldAxis d.face),
      PSet.Mem.congr_right (l.toChart.evaluated d.labelOwn)] using! h.labelSet
  · obtain ⟨_,_,_,_,hu,hf⟩ := h.upper
    rw [l.arrays d,l.families d]
    simpa only [Domains.OrdinalUniversal,Domains.OrdinalCovers,Domains.FamilyIn,SetFunction,q]
      using And.intro hu hf
  · intro J hj
    obtain ⟨_,_,_,_,_,ha,hf,_⟩ := h.lower J ((q (w := J)).mp hj)
    have hn := mt (l.arrays d J).mp ha
    refine ⟨hn,mt (l.families d J).mp hf,fun W hw hW => ?_⟩
    by_contra! he
    exact hn ⟨W,hw,hW,he⟩

end Link
end IU1794.Extension.Internal.Ordinary
end
