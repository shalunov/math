import OrdinaryCardinals1794

/-! Ordinary set predicates for a single run, a row, an ordinal array,
and a family. The same graph F supplies every label on each shared face. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable [Nontrivial I] {X : I → Type u}

structure View (M : Hull.{u}) {I : Type u} (X : I → Type u) (κ : Cardinal.{u}) where
  args : SetObj.{u}
  rules : SetObj.{u}
  reals : SetObj.{u}
  outputs : SetObj.{u}
  assignments : SetObj.{u}
  catalogue : SetObj.{u}

def view (e : Presentation P B) (H : FilterOn M P) (X : I → Type u) (κ : Cardinal.{u}) :
    View M X κ :=
  ⟨eval e H (inputs B I κ),eval e H (decoders B I κ),eval e H (Cantor B),
    eval e H (tables B X),eval e H (labels B X κ),eval e H (powers (decoders B I κ))⟩

namespace View
variable (v : View M X κ)

def AtPoint (D A F : SetObj.{u}) (x : Tuple X) :=
  ∃ t ∈ v.args, ∃ y ∈ v.reals,
    pairSet (key M (coord X x)) y ∈ A ∧
    (∀ i : I, ∃ b ∈ segment M κ, pairSet (key M (tag X x i)) b ∈ F ∧
      pairSet (key M i) b ∈ t) ∧ pairSet t y ∈ D

def Runs (D A F : SetObj.{u}) :=
  ∀ x : Tuple (Axes X M), v.AtPoint D A F (forget X x)

def Row (J W A : SetObj.{u}) :=
  ∃ i ∈ J, ∃ D ∈ v.rules, pairSet i D ∈ W ∧ ∃ F ∈ v.assignments, v.Runs D A F

def Arrays (U J : SetObj.{u}) :=
  ∃ W ∈ U, SetFunction J v.rules W ∧ ∀ A ∈ v.outputs, v.Row J W A

def Families (U J : SetObj.{u}) :=
  ∃ S ∈ v.catalogue, ∃ W ∈ U, SetFunction J S W ∧
    (∀ D ∈ S, ∃ i ∈ J, pairSet i D ∈ W) ∧
    ∀ A ∈ v.outputs, ∃ D ∈ S, ∃ F ∈ v.assignments, v.Runs D A F

end View

variable {e : Presentation P B} {H : FilterOn M P} {m : Interpretation G κ θ}
namespace Link
variable (l : Link e H m)
include l
variable (d : Domains G κ X)
include d

theorem runs (D A F : SetObj.{u}) :
    (view e H X κ).Runs D A F ↔ d.ReadsIn m.model.founded D A F := by
  have step (x : Trace M (Tuple X)) :
      (view e H X κ).AtPoint D A F x.val ↔
        ∃ t ∈ collapse m.model.founded d.args, ∃ y ∈ collapse m.model.founded d.reals,
          pairSet (collapse m.model.founded (d.siteAt x)) y ∈ A ∧
          (∀ i : I, ∃ b ∈ collapse m.model.founded d.alphabet,
            pairSet (collapse m.model.founded (d.faceAt x i)) b ∈ F ∧
              pairSet (collapse m.model.founded (d.argAt i)) b ∈ t) ∧ pairSet t y ∈ D := by
    have p (y) := PSet.Mem.congr_left (w := A) (pairSet_congr
      (l.oldKey d.site (d.point _ x.property)) (.refl y))
    have q (i b) := PSet.Mem.congr_left (w := F) (pairSet_congr
      (l.oldKey d.face (d.tagKey _ x.property i)) (.refl b))
    have r (i b t) := PSet.Mem.congr_left (w := t) (pairSet_congr
      (l.oldKey d.frame.index (d.frame.all i)) (.refl b))
    simp only [View.AtPoint,view,PSet.Mem.congr_right (l.toChart.evaluated d.frame.inputOwn),
      PSet.Mem.congr_right (l.toChart.evaluated d.frame.c),PSet.Mem.congr_right (l.oldOrd m.k),
      p,q,r]
    rfl
  constructor
  · intro h x
    exact (step x).mp (h (fun i => ⟨x.val i,(d.closed.tuple _).mp x.property i⟩))
  · intro h x
    let z : Trace M (Tuple X) := ⟨forget X x,(d.closed.tuple _).mpr fun i => (x i).property⟩
    exact (step z).mpr (h z)

theorem arrays (J : SetObj.{u}) :
    (view e H X κ).Arrays (extension H) J ↔ d.OrdinalUniversal m.model.founded J := by
  simp only [View.Arrays,View.Row,Domains.OrdinalUniversal,Domains.OrdinalCovers,l.runs d]
  simp only [view,
    SetFunction,PSet.Mem.congr_right l.same,
    PSet.Mem.congr_right (l.toChart.evaluated d.frame.decoderOwn),
    PSet.Mem.congr_right (l.toChart.evaluated d.tableOwn),
    PSet.Mem.congr_right (l.toChart.evaluated d.labelOwn)]
  rfl

theorem families (J : SetObj.{u}) :
    (view e H X κ).Families (extension H) J ↔ d.FamilyIn m.model.founded J := by
  simp only [View.Families,Domains.FamilyIn,l.runs d]
  simp only [view,PSet.Mem.congr_right l.same,
    PSet.Mem.congr_right (l.toChart.evaluated (m.laws.pow _ d.frame.decoderOwn).1),
    PSet.Mem.congr_right (l.toChart.evaluated d.tableOwn),
    PSet.Mem.congr_right (l.toChart.evaluated d.labelOwn)]
  rfl

theorem row {J W A : Name B} (hj : Own M J) (hw : Own M W) (ha : Own M A) :
    Full.rowN κ X J W A G ↔
      (view e H X κ).Row (eval e H J) (eval e H W) (eval e H A) := by
  refine Full.exR m (l.toChart.names hj) fun i _ hi =>
    Full.exR m (l.toChart.names d.frame.decoderOwn) fun D _ hd =>
      and_congr (Full.edge m hi hd (l.toChart.names hw)) ?_
  exact Full.exR m (l.toChart.names d.labelOwn) fun F _ hf =>
    (Full.runR m d hd (l.toChart.names ha) hf).trans (l.runs d _ _ _).symm

end Link
end IU1794.Extension.Internal.Ordinary
end
