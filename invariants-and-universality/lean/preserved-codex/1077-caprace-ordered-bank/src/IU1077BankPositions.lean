import IU1077BankOffsets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

def atOccurrence {i : ℕ} {a : Port f} (h : Raw.At D.ports i a) : D.Occ := ⟨i,h.lt⟩

theorem read_occurrence {i : ℕ} {a : Port f} (h : Raw.At D.ports i a) :
    D.port (D.atOccurrence h) = a := (List.getElem?_eq_some_iff.mp h).choose_spec

theorem front_at (u : D.Face) (t : D.Along u) :
    Raw.At D.ports (D.offset u.val + t.val) (D.frontPort u t) :=
  D.in_block u (index_left _ (index_left _ (List.getElem?_eq_getElem t.isLt)))

/-- A forward index on the rear bank is rendered in reverse order, after the rim. -/
theorem rear_at (u : D.Face) (t : D.Along u) :
    Raw.At D.ports (D.offset u.val + (D.stemWidth u + 3 + (D.stemWidth u - 1 - t.val)))
      (mate (D.rearPort u t)) := by
  apply D.in_block u
  let k : Fin (D.tile u).rear.length := ⟨t.val,by rw [D.rear_width]; exact t.isLt⟩
  have he := index_right ((D.tile u).front ++ (D.tile u).rim) (index_turn (D.tile u).rear k)
  have hk : k.val = t.val := rfl
  rw [List.length_append,show (D.tile u).rim.length = 3 from rfl,hk,D.rear_width] at he
  exact he

theorem rim_at (u : D.Face) (j : Fin 3) :
    Raw.At D.ports (D.offset u.val + (D.stemWidth u + j.val)) ((D.tile u).edge j) := by
  have h : Raw.At (D.tile u).rim j.val ((D.tile u).edge j) := by
    fin_cases j <;> rfl
  exact D.in_block u (index_left _ (index_right _ h))

theorem border_size : D.perimeter.length = D.boundary.length := List.length_map _

def borderIndex (k : Fin D.perimeter.length) : Fin D.boundary.length :=
  ⟨k.val,by rw [← D.border_size]; exact k.isLt⟩

theorem border_at (k : Fin D.perimeter.length) :
    Raw.At D.ports ((D.faces.flatMap MarkedFace.contour).length +
      (D.boundary.length - 1 - k.val)) (mate (D.boundary.get (D.borderIndex k))) :=
  index_right _ (index_turn D.boundary (D.borderIndex k))

def frontPos (u : D.Face) (t : D.Along u) := D.atOccurrence (D.front_at u t)
def rearPos (u : D.Face) (t : D.Along u) := D.atOccurrence (D.rear_at u t)
def rimPos (u : D.Face) (j : Fin 3) := D.atOccurrence (D.rim_at u j)
def borderPos (k : Fin D.perimeter.length) := D.atOccurrence (D.border_at k)

theorem front_val (u : D.Face) (t : D.Along u) :
    (D.frontPos u t).val = D.offset u.val + t.val := rfl

theorem rear_val (u : D.Face) (t : D.Along u) :
    (D.rearPos u t).val = D.offset u.val + (D.stemWidth u + 3 +
      (D.stemWidth u - 1 - t.val)) := rfl

theorem rim_val (u : D.Face) (j : Fin 3) :
    (D.rimPos u j).val = D.offset u.val + (D.stemWidth u + j.val) := rfl

theorem border_val (k : Fin D.perimeter.length) :
    (D.borderPos k).val = (D.faces.flatMap MarkedFace.contour).length +
      (D.boundary.length - 1 - k.val) := rfl

theorem front_read (u : D.Face) (t : D.Along u) :
    D.port (D.frontPos u t) = D.frontPort u t := D.read_occurrence _
theorem rear_read (u : D.Face) (t : D.Along u) :
    D.port (D.rearPos u t) = mate (D.rearPort u t) := D.read_occurrence _
theorem rim_read (u : D.Face) (j : Fin 3) :
    D.port (D.rimPos u j) = (D.tile u).edge j := D.read_occurrence _
theorem border_read (k : Fin D.perimeter.length) :
    D.port (D.borderPos k) = mate (D.boundary.get (D.borderIndex k)) := D.read_occurrence _

/-- The two summands of the existing address type specify absolute occurrences. -/
def site : D.Address → D.Occ
  | .inl (u,j) => D.rimPos u j
  | .inr k => D.borderPos k

theorem site_read (a : D.Address) : D.reading (D.site a) = D.atSide a := by
  rcases a with ⟨u,j⟩|k
  · rw [reading,site,D.rim_read]; rfl
  rw [reading,site,D.border_read,atSide]
  have h : D.perimeter.get k = D.arrow (D.boundary.get (D.borderIndex k)) := by
    exact List.getElem_map D.arrow (l := D.boundary) (i := k.val) (h := k.isLt)
  rw [h]; rfl

theorem site_injective : Function.Injective D.site := by
  intro a b he
  exact D.atSide_injective ((D.site_read a).symm.trans
    ((congrArg D.reading he).trans (D.site_read b)))

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
