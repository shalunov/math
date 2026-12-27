import IU1077FreeBacktrack
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
variable {x y z : Node f} {l p q r w : List (Dart f)}

/-- The cyclic successor on the three oriented edge positions. -/
def following : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

/-- Both orientations start at the a vertex of the same chamber. -/
def signedDart (f : E →* G) (t : Triangle G) : Bool → Fin 3 → Dart f
  | true,0 => baseSide f t
  | true,1 => rightSide f t
  | true,2 => flip f (leftSide f t)
  | false,0 => leftSide f t
  | false,1 => flip f (rightSide f t)
  | false,2 => flip f (baseSide f t)

def signedVertex (f : E →* G) (t : Triangle G) : Bool → Fin 3 → Node f
  | _,0 => node f .a t.1
  | true,1 | false,2 => node f .b t.1
  | true,2 | false,1 => node f (.c t.2) t.1

theorem signed_incidence (f : E →* G) (t : Triangle G) (b : Bool) (j : Fin 3) :
    source f (signedDart f t b j) = signedVertex f t b j ∧
    target f (signedDart f t b j) = signedVertex f t b (following j) := by
  cases b <;> fin_cases j <;> exact ⟨rfl,rfl⟩

def circuit (f : E →* G) (t : Triangle G) (b : Bool) :=
  [signedDart f t b 0,signedDart f t b 1,signedDart f t b 2]

theorem circuit_read (f : E →* G) (t : Triangle G) (b : Bool) :
    List.ofFn (signedDart f t b) = circuit f t b := by
  simp [List.ofFn_succ,circuit]

theorem circuit_forward (f : E →* G) (t : Triangle G) :
    circuit f t true = [baseSide f t,rightSide f t,flip f (leftSide f t)] := rfl

theorem circuit_reverse (f : E →* G) (t : Triangle G) (b : Bool) :
    reversed f (circuit f t b) = circuit f t (!b) := by
  cases b <;> rfl

theorem circuit_closed (f : E →* G) (t : Triangle G) (b : Bool) :
    Travel f (node f .a t.1) (node f .a t.1) (circuit f t b) := by
  cases b <;> exact Runs.path ⟨rfl,rfl,rfl,rfl⟩

/-- One triangular occurrence, with the actual path from the common
root to its initial corner. Repeated chamber labels remain separate. -/
structure RootedFace (f : E →* G) (x : Node f) where
  chamber : Triangle G
  positive : Bool
  stem : List (Dart f)
  rooted : Travel f x (node f .a chamber.1) stem

namespace RootedFace

def side (u : RootedFace f x) : Fin 3 → Dart f := signedDart f u.chamber u.positive
def corner (u : RootedFace f x) : Fin 3 → Node f := signedVertex f u.chamber u.positive
def rim (u : RootedFace f x) := circuit f u.chamber u.positive
def contour (u : RootedFace f x) := u.stem ++ u.rim ++ reversed f u.stem

theorem incidence (u : RootedFace f x) (j : Fin 3) :
    source f (u.side j) = u.corner j ∧ target f (u.side j) = u.corner (following j) :=
  signed_incidence ..

theorem attached (u : RootedFace f x) : Travel f x (u.corner 0) u.stem := by
  have h : u.corner 0 = node f .a u.chamber.1 := by
    unfold corner; cases u.positive <;> rfl
  rw [h]; exact u.rooted

theorem rim_read (u : RootedFace f x) : List.ofFn u.side = u.rim := circuit_read ..
theorem closed (u : RootedFace f x) : Travel f x x u.contour :=
  .chain (.chain u.rooted (circuit_closed ..)) u.rooted.reverse

end RootedFace

def bouquet (L : List (RootedFace f x)) : List (Dart f) := L.flatMap RootedFace.contour

theorem bouquet_closed (L : List (RootedFace f x)) : Travel f x x (bouquet L) := by
  induction L with
  | nil => exact .idle x
  | cons a _ ih => exact a.closed.chain ih

theorem bouquet_join (A B : List (RootedFace f x)) :
    bouquet (A ++ B) = bouquet A ++ bouquet B := List.flatMap_append

end IU1077.Cap.Development.Incidence
