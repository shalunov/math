import IU1077BoundaryStep
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}

/-- A finite, composable history with both endpoint vertices fixed.
The empty history carries a traversal of its unchanged boundary. -/
inductive BoundaryTrace (f : E →* G) (x y : Node f) :
    List (Dart f) → List (Dart f) → Type
  | idle {p} : Travel f x y p → BoundaryTrace f x y p p
  | next {p q r} : BoundaryStep f x y p q → BoundaryTrace f x y q r → BoundaryTrace f x y p r

variable {x y z : Node f} {l p q r w : List (Dart f)}
namespace BoundaryTrace

def single (s : BoundaryStep f x y p q) : BoundaryTrace f x y p q :=
  .next s (.idle s.valid.2)

def length {p q : List (Dart f)} (u : BoundaryTrace f x y p q) : ℕ :=
  match u with
  | .idle _ => 0
  | .next _ t => t.length + 1

def concat {p q r : List (Dart f)} (u : BoundaryTrace f x y p q) (v : BoundaryTrace f x y q r) :
    BoundaryTrace f x y p r :=
  match u with
  | .idle _ => v
  | .next s t => .next s (t.concat v)

theorem length_concat (u : BoundaryTrace f x y p q) (v : BoundaryTrace f x y q r) :
    (u.concat v).length = u.length + v.length := by
  induction u with
  | idle => simp [concat,length]
  | next s t ih => rw [concat,length,length,ih]; omega

def opposite {p q : List (Dart f)} (u : BoundaryTrace f x y p q) : BoundaryTrace f x y q p :=
  match u with
  | .idle h => .idle h
  | .next s t => t.opposite.concat (single s.opposite)

theorem length_opposite (u : BoundaryTrace f x y p q) : u.opposite.length = u.length := by
  induction u with
  | idle => rfl
  | next s t ih => rw [opposite,length_concat,ih]; rfl

theorem move (u : BoundaryTrace f x y p q) : Move f x y p q := by
  induction u with
  | idle h => exact .same h
  | next s _ ih => exact .trans s.move ih

theorem valid (u : BoundaryTrace f x y p q) : Travel f x y p ∧ Travel f x y q :=
  u.move.valid

def before {p q : List (Dart f)} (h : Travel f x y l) (u : BoundaryTrace f y z p q) :
    BoundaryTrace f x z (l ++ p) (l ++ q) :=
  match u with
  | .idle t => .idle (.chain h t)
  | .next s t => .next (s.before h) (t.before h)

def after {p q : List (Dart f)} (u : BoundaryTrace f x y p q) (h : Travel f y z r) :
    BoundaryTrace f x z (p ++ r) (q ++ r) :=
  match u with
  | .idle t => .idle (.chain t h)
  | .next s t => .next (s.after h) (t.after h)

/-- Perform the entire left history with the old right path held fixed,
then perform the right history with the new left path held fixed. -/
def chain (u : BoundaryTrace f x y p q) (v : BoundaryTrace f y z r w) :
    BoundaryTrace f x z (p ++ r) (q ++ w) :=
  (u.after v.valid.1).concat (v.before u.valid.2)

end BoundaryTrace

theorem Move.decompose (h : Move f x y p q) : Nonempty (BoundaryTrace f x y p q) := by
  induction h with
  | same t => exact ⟨.idle t⟩
  | symm _ ih => exact ih.map BoundaryTrace.opposite
  | trans _ _ ih ik =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := ik
    exact ⟨a.concat b⟩
  | chain _ _ ih ik =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := ik
    exact ⟨a.chain b⟩
  | cancel e s g => exact ⟨.single (.single (.erase (dart f e s g)))⟩
  | face i g => exact ⟨.single (.single (.shrink (g,i)))⟩

theorem trace_iff : Nonempty (BoundaryTrace f x y p q) ↔ Move f x y p q :=
  ⟨fun ⟨t⟩ => t.move, Move.decompose⟩

theorem upstairs_trace {a : Node up} {r : List (Dart up)} (h : Travel up a a r) :
    Nonempty (BoundaryTrace up a a r []) :=
  (contract h).decompose
end IU1077.Cap.Development.Incidence
