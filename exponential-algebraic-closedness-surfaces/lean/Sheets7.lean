module
public import ArcLift
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP
variable {n : ℕ} {J : Type} {R : Space n → Output J → Prop}

/-- A cylindrical cell, with the open coordinates of the label fiber
normalized to a cube. The dimension-zero cube has one element. -/
structure Strip (n : ℕ) (J : Type) where
  S : Set (Space n)
  base : Form true (vars n) (fun x => x ∈ S)
  q : ℕ
  f : Space n → Space q → Output J
  graph : Form true (joint (vars q) (inputs n J))
    (fun z => cube z.1 ∧ z.2.1 ∈ S ∧ f z.2.1 z.1 = z.2.2)
  vertical : ∀ x ∈ S, ContinuousOn (f x) {v | cube v}
  horizontal : ∀ v, cube v → ContinuousOn (fun x => f x v) S

def Covers {k : ℕ} (R : Space n → Output J → Prop) (F : Fin k → Strip n J) :=
  ∀ x u, R x u ↔ ∃ j, x ∈ (F j).S ∧ ∃ v, cube v ∧ (F j).f x v = u

theorem cube_formula {p : ℕ} (x : Space n) :
    DefinedOn false (vars n) (fun _ : Space p => x) {v | cube v} := by
  let U := joint (vars p) (vars n)
  have h (i) : Expr false U (fun z => (z.1 i:ℂ)) := .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have e (j) : Expr false U (fun z => (z.2 j:ℂ)) := .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have h1 : Form false U (fun z => cube z.1) := by
    unfold cube
    apply Form.all
    intro i
    simpa using (Form.lt (.const 0) (h i)).conj (Form.lt (h i) (.const 1))
  have h2 : Form false U (fun z => x = z.2) := by
    simp_rw [funext_iff]
    apply Form.all
    intro j
    simpa using Form.eq (.const (x j:ℂ)) (e j)
  exact h1.conj h2

namespace Strip
variable (F : Strip n J)

def sheet (v : Space F.q) (x : Space n) := F.f x v

theorem sheet_def {v : Space F.q} (hv : cube v) :
    DefinedOn true (labelVars J) (F.sheet v) F.S := by
  have h : Form true (joint (vars n) (labelVars J))
      (fun z => cube v ∧ z.1 ∈ F.S ∧ F.f z.1 v = z.2) := by
    apply F.graph.subst_input id (fun z : PlaneData n J => (v,z))
    rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,(⟨i,rfl⟩|⟨i,j,rfl⟩),rfl⟩)
    · exact .const (v i : ℂ)
    · exact .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
    · exact .var (Or.inr ⟨_,⟨i,j,rfl⟩,rfl⟩)
  exact h.congr (fun _ => and_iff_right hv)

theorem vertical_def {x : Space n} (hx : x ∈ F.S) :
    DefinedOn true (inputs n J) (fun v => (x,F.f x v)) {v | cube v} := by
  let U := joint (vars F.q) (inputs n J)
  have he : Form true U (fun z => x = z.2.1) := by
    simp_rw [funext_iff]
    apply Form.all
    intro i
    have hv : Expr true U (fun z => (z.2.1 i:ℂ)) := .var (Or.inr ⟨_,Or.inl ⟨i,rfl⟩,rfl⟩)
    simpa using Form.eq (.const (x i:ℂ)) hv
  apply (he.conj F.graph).congr
  rintro ⟨v,y,u⟩
  change x = y ∧ cube v ∧ y ∈ F.S ∧ F.f y v = u ↔ cube v ∧ (x,F.f x v) = (y,u)
  constructor
  · rintro ⟨rfl,h,_,rfl⟩
    exact ⟨h,rfl⟩
  rintro ⟨h,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨rfl,h,hx,rfl⟩

def middle : Space F.q := fun _ => 1/2

theorem inside : cube F.middle := fun _ => by unfold middle; norm_num

/-- A horizontal arc in one fixed section, or a vertical change at one period. -/
def Moves [Fintype J] :=
  HasArc (fun x u => x ∈ F.S ∧ F.sheet F.middle x = u) ∨
  ∃ x ∈ F.S, ∃ v, cube v ∧ F.f x v ≠ F.sheet F.middle x

theorem collapse [Fintype J] (ha : ¬ F.Moves)
    {x : Space n} (hx : x ∈ F.S) {v : Space F.q} (hv : cube v) :
    F.f x v = F.sheet F.middle x :=
  by_contra fun hne => ha (Or.inr ⟨x,hx,v,hv,hne⟩)

end Strip
end EAC.ResultI.Count.HP
end
