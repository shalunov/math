import IU1077CosetProjection
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup

namespace Incidence
variable {G : Type} [Group G] (f : E →* G)

abbrev Node := Σ v : V, G ⧸ v.K.map f
abbrev Dart := Σ d : Edge × Bool, G ⧸ d.1.K.map f

def start (e : Edge) (s : Bool) := if s then e.src else e.dst
def stop (e : Edge) (s : Bool) := if s then e.dst else e.src

theorem start_le (e : Edge) (s : Bool) : e.K ≤ (start e s).K := by
  cases s
  · exact e.hi
  exact e.lo
theorem stop_le (e : Edge) (s : Bool) : e.K ≤ (stop e s).K := by
  cases s
  · exact e.lo
  exact e.hi

def node (v : V) (g : G) : Node f := ⟨v,QuotientGroup.mk g⟩
def dart (e : Edge) (s : Bool) (g : G) : Dart f := ⟨(e,s),QuotientGroup.mk g⟩

theorem node_eq {v : V} {g h : G} :
    node f v g = node f v h ↔ g⁻¹*h ∈ v.K.map f := by
  simp only [node,Sigma.mk.inj_iff,heq_eq_eq,true_and,QuotientGroup.eq]

theorem dart_eq {e : Edge} {s : Bool} {g h : G} :
    dart f e s g = dart f e s h ↔ g⁻¹*h ∈ e.K.map f := by
  simp only [dart,Sigma.mk.inj_iff,heq_eq_eq,true_and,QuotientGroup.eq]

theorem rechart (v : V) (g : G) (u : v.K) : node f v (g * f u) = node f v g := by
  symm
  rw [node_eq,inv_mul_cancel_left]
  exact ⟨_,u.property,rfl⟩

theorem reedge (e : Edge) (s : Bool) (g : G) (u : e.K) :
    dart f e s (g * f u) = dart f e s g := by
  symm
  rw [dart_eq,inv_mul_cancel_left]
  exact ⟨_,u.property,rfl⟩

theorem frames {v : V} {g h : G} (he : node f v g = node f v h) :
    ∃ x : v.K, g * f x = h := by
  obtain ⟨x,hx,hf⟩ := (node_eq f).mp he
  exact ⟨⟨x,hx⟩,by change g * f x = h; rw [hf,mul_inv_cancel_left]⟩

theorem every_node (x : Node f) : ∃ v g, x = node f v g := by
  obtain ⟨v,y⟩ := x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨v,g,rfl⟩

theorem every_dart (x : Dart f) : ∃ e s g, x = dart f e s g := by
  obtain ⟨⟨e,s⟩,y⟩ := x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨e,s,g,rfl⟩

/-- The two face maps on each oriented edge are induced by inclusion. -/
def source (d : Dart f) : Node f :=
  ⟨start d.1.1 d.1.2,sendCoset (H := d.1.1.K.map f)
    (K := (start d.1.1 d.1.2).K.map f) (MonoidHom.id G)
      (fun _ hx => map_mono (start_le _ _) hx) d.2⟩
def target (d : Dart f) : Node f :=
  ⟨stop d.1.1 d.1.2,sendCoset (H := d.1.1.K.map f)
    (K := (stop d.1.1 d.1.2).K.map f) (MonoidHom.id G)
      (fun _ hx => map_mono (stop_le _ _) hx) d.2⟩

@[simp] theorem source_dart (e : Edge) (s : Bool) (g : G) :
    source f (dart f e s g) = node f (start e s) g := rfl
@[simp] theorem target_dart (e : Edge) (s : Bool) (g : G) :
    target f (dart f e s g) = node f (stop e s) g := rfl

def flip (d : Dart f) : Dart f := ⟨(d.1.1,!d.1.2),d.2⟩
theorem flip_flip (d : Dart f) : flip f (flip f d) = d := by
  obtain ⟨e,s,g,rfl⟩ := every_dart f d
  cases s <;> rfl

/-- The face group is trivial. A triangle has a literal chamber
coordinate and a slot. The shared edge has a trivial group as well. -/
abbrev Triangle (G : Type) := G × Slot

def baseSide (p : Triangle G) := dart f .ab true p.1
def leftSide (p : Triangle G) := dart f (.ac p.2) true p.1
def rightSide (p : Triangle G) := dart f (.bc p.2) true p.1

theorem corners (p : Triangle G) :
    source f (baseSide f p) = source f (leftSide f p) ∧
    target f (baseSide f p) = source f (rightSide f p) ∧
    target f (rightSide f p) = target f (leftSide f p) := ⟨rfl,rfl,rfl⟩

theorem common_side (p q : Triangle G) : baseSide f p = baseSide f q ↔ p.1 = q.1 := by
  rw [baseSide,baseSide,dart_eq]
  change _ ∈ (⊥ : Subgroup E).map f ↔ _
  rw [Subgroup.map_bot,mem_bot,inv_mul_eq_one]

theorem cell_injective {p q : Triangle G}
    (h : baseSide f p = baseSide f q) (k : leftSide f p = leftSide f q) : p = q :=
  Prod.ext ((common_side f p q).mp h) (Edge.ac.inj (congrArg (fun d : Dart f => d.1.1) k))

def translate (g : G) (x : Node f) : Node f := ⟨x.1,g • x.2⟩
def translateEdge (g : G) (x : Dart f) : Dart f := ⟨x.1,g • x.2⟩
theorem translate_node (g h : G) (v : V) :
    translate f g (node f v h) = node f v (g*h) := rfl
theorem translate_dart (g h : G) (e : Edge) (s : Bool) :
    translateEdge f g (dart f e s h) = dart f e s (g*h) := rfl

end Incidence

end
end IU1077.Cap.Development
