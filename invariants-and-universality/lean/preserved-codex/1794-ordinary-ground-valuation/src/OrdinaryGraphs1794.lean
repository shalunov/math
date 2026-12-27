import GroundFilter1794

/-! Compute products, graph edges, the full internal graph space and powersets
in the independent extension by hereditary names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


structure Link (e : Presentation P B) (H : FilterOn M P) (m : Interpretation G κ θ) : Prop
    extends Chart e H m where
  code : Coding e M
  read : Reading e M
  faithful : Faithful e H
  ground : GroundGeneric H

abbrev axisSet (M : Hull.{u}) (I : Type u) := old M (carrierCode I)
abbrev segment (M : Hull.{u}) (κ : Cardinal.{u}) := old M (ordPreset κ.ord)

variable {e : Presentation P B} {H : FilterOn M P} {m : Interpretation G κ θ}
namespace Link
variable (l : Link e H m)
include l

theorem same : (extension H).Equiv m.U := l.toChart.universeEq l.code l.read l.faithful

theorem down {x y : SetObj.{u}} (hx : x ∈ extension H) (hy : y ∈ x) : y ∈ extension H :=
  (PSet.Mem.congr_right l.same).mpr (transitive _ ((PSet.Mem.congr_right l.same).mp hx) hy)

theorem graph_mem (a : Access G I) {t : I → Name B} (ht : Own M t) (z : SetObj.{u}) :
    z ∈ eval e H (graph t) ↔ ∃ i : I, Has M i ∧ z.Equiv (pairSet (key M i) (eval e H (t i))) := by
  have h (i : I) (hi : Has M i) :
      (eval e H (pair (keyName B i) (t i))).Equiv (pairSet (key M i) (eval e H (t i))) := by
    apply (l.toChart.pair (a.key _ hi) ((a.code _ ht).2.1 _ hi)).trans
    exact pairSet_congr (of_eq (eval_check e H _)) (.refl _)
  rw [eval_mem]
  constructor
  · rintro ⟨i,hi,_,ez⟩
    exact ⟨i,hi,ez.trans (h i hi)⟩
  · rintro ⟨i,hi,ez⟩
    obtain ⟨p,hp⟩ := H.nonempty
    exact ⟨i,hi,⟨_,hp,le_top⟩,ez.trans (h i hi).symm⟩

variable {a b : Name B}

theorem product_mem (ha : Own M a) (hb : Own M b) (z : SetObj.{u}) :
    z ∈ eval e H (product a b) ↔ ∃ x ∈ eval e H a, ∃ y ∈ eval e H b, z.Equiv (pairSet x y) := by
  have w := m.model.founded
  simp only [PSet.Mem.congr_right (l.toChart.evaluated (m.laws.prod _ ha _ hb).1),
    PSet.Mem.congr_right (l.toChart.evaluated ha),PSet.Mem.congr_right (l.toChart.evaluated hb)]
  rw [collapse_mem]
  constructor
  · rintro ⟨t,ht,et⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := (m.laws.productOf ha hb t).mp ht
    exact ⟨_,(collapse_mem w _ _).mpr ⟨x,hx,.refl _⟩,_,(collapse_mem w _ _).mpr ⟨y,hy,.refl _⟩,
      et.trans (collapse_pair w m.kur x y)⟩
  · rintro ⟨x,hx,y,hy,ez⟩
    obtain ⟨i,hi,ei⟩ := (collapse_mem w _ _).mp hx
    obtain ⟨j,hj,ej⟩ := (collapse_mem w _ _).mp hy
    exact ⟨_,(m.laws.productOf ha hb _).mpr ⟨i,j,hi,hj,rfl⟩,
      (ez.trans (pairSet_congr ei ej)).trans (collapse_pair w m.kur i j).symm⟩

theorem funSpace (ha : Own M a) (hb : Own M b) :
    FullFunctions (extension H) (eval e H a) (eval e H b) (eval e H (space a b)) := by
  intro x hx
  simp only [SetFunction,PSet.Mem.congr_right (l.toChart.evaluated ha),
    PSet.Mem.congr_right (l.toChart.evaluated hb),
    PSet.Mem.congr_right (l.toChart.evaluated (m.laws.funs _ ha _ hb).1)]
  exact collapse_space m.model.founded m.model.ext m.kur (m.laws.spaceOf ha hb)
    x ((PSet.Mem.congr_right l.same).mp hx)

theorem subsets (ha : Own M a) :
    FullSubsets (extension H) (eval e H a) (eval e H (powers a)) := by
  intro x hx
  rw [PSet.Mem.congr_right (l.toChart.evaluated (m.laws.pow _ ha).1),
    collapse_power m.model.founded m.model.ext (m.laws.powerOf ha) x
      ((PSet.Mem.congr_right l.same).mp hx),PSet.subset_iff,PSet.subset_iff]
  simp only [PSet.Mem.congr_right (l.toChart.evaluated ha)]

theorem oldOrd {q : Cardinal.{u}} (h : Own M (ord B q)) :
    (segment M q).Equiv (collapse m.model.founded (value G _ h)) :=
  (of_eq (eval_check e H _).symm).trans (l.toChart.evaluated h)

theorem oldAxis (a : Access G I) :
    (axisSet M I).Equiv (collapse m.model.founded (value G _ a.named)) :=
  (of_eq (eval_check e H _).symm).trans (l.toChart.evaluated a.named)

theorem oldKey (a : Access G I) {i : I} (hi : Has M i) :
    (key M i).Equiv (collapse m.model.founded (value G _ (a.key _ hi))) :=
  (of_eq (eval_check e H _).symm).trans (l.toChart.evaluated (a.key _ hi))

end Link
end IU1794.Extension.Internal.Ordinary
end
