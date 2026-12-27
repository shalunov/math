import IU1077SeedFundamental
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}

theorem flip_source (d : Dart f) : source f (flip f d) = target f d := by
  obtain ⟨e,s,g,rfl⟩ := every_dart f d
  cases s <;> rfl

theorem flip_target (d : Dart f) : target f (flip f d) = source f d := by
  rw [← flip_source,flip_flip]

theorem flip_ne (d : Dart f) : flip f d ≠ d := by
  intro he
  have h : (!d.1.2) = d.1.2 := congrArg (fun a : Dart f => a.1.2) he
  revert h
  cases d.1.2 <;> decide

theorem Travel.one (d : Dart f) : Travel f (source f d) (target f d) [d] :=
  Runs.path ⟨rfl,rfl⟩

theorem Travel.spur (d : Dart f) : Travel f (source f d) (source f d) [d,flip f d] :=
  Runs.path ⟨rfl,flip_source _,flip_target _⟩

theorem Move.spur (d : Dart f) : Move f (source f d) (source f d) [d,flip f d] [] := by
  obtain ⟨e,s,g,rfl⟩ := every_dart f d
  exact .cancel e s g

/-- Only the four oriented primitive substitutions. A chamber is
specified by a group coordinate and one of the original nine slots. -/
inductive Cut (f : E →* G) : Node f → Node f → List (Dart f) → List (Dart f) → Type
  | erase (d) : Cut f (source f d) (source f d) [d,flip f d] []
  | insert (d) : Cut f (source f d) (source f d) [] [d,flip f d]
  | shrink (t : Triangle G) : Cut f (node f .a t.1) (node f (.c t.2) t.1)
      [baseSide f t,rightSide f t] [leftSide f t]
  | expand (t : Triangle G) : Cut f (node f .a t.1) (node f (.c t.2) t.1)
      [leftSide f t] [baseSide f t,rightSide f t]

/-- Exactly one substitution, at a specified position in a composable path. -/
inductive BoundaryStep (f : E →* G) (x y : Node f) :
    List (Dart f) → List (Dart f) → Type
  | atPath {a b l r p q} : Travel f x a l → Cut f a b p q → Travel f b y r →
      BoundaryStep f x y (l ++ p ++ r) (l ++ q ++ r)

variable {x y z : Node f} {p q r l : List (Dart f)}

def Cut.opposite (k : Cut f x y p q) : Cut f x y q p :=
  match k with
  | .erase d => .insert d
  | .insert d => .erase d
  | .shrink t => .expand t
  | .expand t => .shrink t

theorem Cut.move (k : Cut f x y p q) : Move f x y p q := by
  cases k with
  | erase d => exact .spur d
  | insert d => exact .symm (.spur d)
  | shrink t => exact .face t.2 t.1
  | expand t => exact .symm (.face t.2 t.1)

namespace BoundaryStep

def single (k : Cut f x y p q) : BoundaryStep f x y p q := by
  simpa only [List.nil_append,List.append_nil] using atPath (.idle x) k (.idle y)

def opposite (s : BoundaryStep f x y p q) : BoundaryStep f x y q p :=
  match s with
  | .atPath h k t => .atPath h k.opposite t

theorem move (s : BoundaryStep f x y p q) : Move f x y p q := by
  cases s with
  | atPath h k t => exact .chain (.chain (.same h) k.move) (.same t)

theorem valid (s : BoundaryStep f x y p q) : Travel f x y p ∧ Travel f x y q :=
  s.move.valid

def before (h : Travel f x y l) (s : BoundaryStep f y z p q) :
    BoundaryStep f x z (l ++ p) (l ++ q) := by
  cases s with
  | atPath a k b =>
    simpa only [List.append_assoc] using atPath (.chain h a) k b

def after (s : BoundaryStep f x y p q) (h : Travel f y z r) :
    BoundaryStep f x z (p ++ r) (q ++ r) := by
  cases s with
  | atPath a k b =>
    simpa only [List.append_assoc] using atPath a k (.chain b h)

end BoundaryStep
end IU1077.Cap.Development.Incidence
