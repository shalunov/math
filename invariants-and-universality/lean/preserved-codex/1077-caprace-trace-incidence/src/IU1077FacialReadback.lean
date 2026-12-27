import IU1077SignedChambers
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
variable {x y z : Node f} {l p q r w : List (Dart f)}

theorem Backtrack.difference (h : Backtrack f x y p q) :
    Backtrack f x x (p ++ reversed f q) [] :=
  (h.after h.valid.2.reverse).trans (Backtrack.undo h.valid.2)

/-- A spur contributes no faces. Each substitution contributes exactly
one chamber with the sign of the oriented difference and the same stem. -/
def Cut.record (k : Cut f y z p q) (h : Travel f x y l) : List (RootedFace f x) := by
  cases k with
  | erase | insert => exact []
  | shrink t => exact [⟨t,true,l,h⟩]
  | expand t => exact [⟨t,false,l,h⟩]

theorem Backtrack.keep_of_eq (h : Travel f x y r) (hp : p = r) (hq : q = r) :
    Backtrack f x y p q := by rw [hp,hq]; exact .keep h

theorem Cut.readback (k : Cut f y z p q) (h : Travel f x y l) :
    Backtrack f x x ((l ++ p) ++ reversed f (l ++ q)) (bouquet (k.record h)) := by
  cases k with
  | erase d => exact ((Backtrack.erase d).before h).difference
  | insert d => exact ((Backtrack.erase d).symm.before h).difference
  | shrink t =>
    have ht := (RootedFace.mk t true l h).closed
    rw [reverse_join]
    apply Backtrack.keep_of_eq ht
    simp only [RootedFace.contour,RootedFace.rim,circuit_forward,List.append_assoc]; rfl
    simp [bouquet,Cut.record]
  | expand t =>
    have ht := (RootedFace.mk t false l h).closed
    rw [reverse_join]
    apply Backtrack.keep_of_eq ht
    simp only [RootedFace.contour,RootedFace.rim,List.append_assoc]; rfl
    simp [bouquet,Cut.record]

def BoundaryStep.faces (s : BoundaryStep f x y p q) : List (RootedFace f x) :=
  match s with
  | .atPath h k _ => k.record h

theorem BoundaryStep.readback (s : BoundaryStep f x y p q) :
    Backtrack f x x (p ++ reversed f q) (bouquet s.faces) := by
  cases s with
  | atPath h k t =>
    obtain ⟨a,b⟩ := k.move.valid
    exact (Backtrack.suffix (h.chain a) (h.chain b) t).trans (k.readback h)

def BoundaryTrace.faces {p q : List (Dart f)} (t : BoundaryTrace f x y p q) :
    List (RootedFace f x) :=
  match t with
  | .idle _ => []
  | .next s u => s.faces ++ u.faces

theorem BoundaryTrace.readback (t : BoundaryTrace f x y p q) :
    Backtrack f x x (p ++ reversed f q) (bouquet t.faces) := by
  induction t with
  | idle h => exact Backtrack.undo h
  | next s t ih =>
    rw [faces,bouquet_join]
    exact Backtrack.telescope s.valid.1 s.valid.2 t.valid.2 s.readback ih

theorem BoundaryTrace.bound (t : BoundaryTrace f x y p q) :
    t.faces.length ≤ t.length := by
  induction t with
  | idle => exact Nat.le_refl 0
  | next s t ih =>
    have hs : s.faces.length ≤ 1 := by
      cases s with | atPath _ k _ => cases k <;> simp [BoundaryStep.faces,Cut.record]
    rw [faces,List.length_append,length]; omega

/-- The stored data are faces with stems and a free path comparison.
This definition mentions neither Move nor a disk. -/
structure PreDiagram (f : E →* G) (x : Node f) (r : List (Dart f)) where
  faces : List (RootedFace f x)
  readback : Backtrack f x x r (bouquet faces)

def BoundaryTrace.preDiagram (t : BoundaryTrace f x x r []) : PreDiagram f x r :=
  ⟨t.faces,by simpa only [show reversed f [] = [] from rfl,List.append_nil] using t.readback⟩

theorem upstairs_preDiagram {a : Node up} {r : List (Dart up)} (h : Travel up a a r) :
    Nonempty (PreDiagram up a r) :=
  (upstairs_trace h).map BoundaryTrace.preDiagram
end IU1077.Cap.Development.Incidence
