import IU1077SeedFundamental
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup

namespace Incidence
variable {G : Type} [Group G] (f : E →* G)

def Index : V → Type
  | .a | .b => Slot
  | .c _ => Bool

def outer : (v : V) → Index v → Edge
  | .a, i => .ac i
  | .b, i => .bc i
  | .c i, false => .ac i
  | .c i, true => .bc i
def outward : V → Bool
  | .a | .b => true
  | .c _ => false
def panel (v) (i : Index v) := (outer v i).K

theorem outer_injective (v : V) : Injective (outer v) := by
  cases v with
  | a => exact fun _ _ h => Edge.ac.inj h
  | b => exact fun _ _ h => Edge.bc.inj h
  | c i =>
    intro j k
    change Bool at j k
    cases j <;> cases k <;> intro h <;> first | rfl | contradiction

theorem outward_start (v) (i : Index v) : start (outer v i) (outward v) = v := by
  cases v with
  | a | b => rfl
  | c _ => change Bool at i; cases i <;> rfl

theorem panel_le (v) (i : Index v) : panel v i ≤ v.K := by
  have h := start_le (outer v i) (outward v)
  rw [outward_start] at h
  exact h

def spoke (v) (i : Index v) (g : G) : Dart f :=
  dart f (outer v i) (outward v) g

theorem spoke_eq {v} {i : Index v} {g h : G} :
    spoke f v i g = spoke f v i h ↔ g⁻¹*h ∈ (panel v i).map f :=
  dart_eq f

theorem spoke_tag {v} {i j : Index v} {g h : G} (e : spoke f v i g = spoke f v j h) :
    i = j := outer_injective _ (congrArg (fun d : Dart f => d.1.1) e)

theorem spoke_vertex (v) (i : Index v) (g : G) :
    source f (spoke f v i g) = node f v g := by
  rw [spoke,source_dart,outward_start]

/-- In the a and b links one vertex class consists of actual base
darts. In the c link the same coordinate names the subdivision point
of the triangle corner. -/
def Hub (f : E →* G) : V → Type
  | .a | .b => Dart f
  | .c _ => Triangle G

def hub : (v : V) → G → Hub f v
  | .a,g => dart f .ab true g
  | .b,g => dart f .ab false g
  | .c i,g => (g,i)

theorem hub_injective (v : V) : Injective (hub f v) := by
  intro g h he
  cases v with
  | a => exact (common_side f (g,0) (h,0)).mp he
  | b =>
    have hh : g⁻¹*h ∈ (⊥ : Subgroup E).map f := (dart_eq f (e := .ab) (s := false)).mp he
    rwa [Subgroup.map_bot,mem_bot,inv_mul_eq_one] at hh
  | c _ => exact congrArg Prod.fst he

/-- Literal corner incidence defined from the three face maps. -/
def Corner : (v : V) → Node f → Hub f v → Dart f → Prop
  | .a,x,h,d => ∃ t, source f (baseSide f t) = x ∧ h = baseSide f t ∧ d = leftSide f t
  | .b,x,h,d => ∃ t, target f (baseSide f t) = x ∧ h = flip f (baseSide f t) ∧ d = rightSide f t
  | .c i,x,t,d => t.2 = i ∧ target f (leftSide f t) = x ∧
      (d = flip f (leftSide f t) ∨ d = flip f (rightSide f t))

theorem corners_at (v : V) (x : Node f) (g : G) (d : Dart f) :
    Corner f v x (hub f v g) d ↔ node f v g = x ∧ ∃ i, d = spoke f v i g := by
  cases v with
  | a =>
    constructor
    · rintro ⟨⟨h,i⟩,hx,he,hd⟩
      have e := hub_injective f .a (a₁ := g) (a₂ := h) he
      subst h
      exact ⟨hx,i,hd⟩
    rintro ⟨hx,i,hd⟩
    exact ⟨(g,i),hx,rfl,hd⟩
  | b =>
    constructor
    · rintro ⟨⟨h,i⟩,hx,he,hd⟩
      have e := hub_injective f .b (a₁ := g) (a₂ := h) he
      subst h
      exact ⟨hx,i,hd⟩
    rintro ⟨hx,i,hd⟩
    exact ⟨(g,i),hx,rfl,hd⟩
  | c i =>
    constructor
    · rintro ⟨_,hx,h|h⟩
      · exact ⟨hx,false,h⟩
      exact ⟨hx,true,h⟩
    rintro ⟨hx,j,h⟩
    change Bool at j
    cases j
    · exact ⟨rfl,hx,Or.inl h⟩
    exact ⟨rfl,hx,Or.inr h⟩

end Incidence

end
end IU1077.Cap.Development
