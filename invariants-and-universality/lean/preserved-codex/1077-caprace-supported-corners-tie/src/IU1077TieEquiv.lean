import IU1077TieBlocks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

def fromPoint : D.Point → D.Joint := Quot.lift D.encode (fun _ _ h => h.encoded)
def fromSupported (y : ↥D.vertices) := D.fromPoint y.val

theorem fromPoint_root : D.fromPoint D.root = D.joint 0 := rfl

theorem fromPoint_occ (i : D.Occ) :
    D.fromPoint (D.point (some (D.port i))) = D.joint i.val ∧
    D.fromPoint (D.point (some (mate (D.port i)))) = D.joint (i.val+1) :=
  ⟨D.encode_occ i,D.encode_after (D.occ_at i)⟩

theorem joint_left (z : D.Joint) : D.fromPoint (D.toPoint z) = z := by
  obtain ⟨n,hn,rfl⟩ := D.joint_represent z
  rcases hn.eq_or_lt with h|h
  · rw [h,D.joint_wrap,D.toPoint_root,D.fromPoint_root]
  let i : D.Occ := ⟨n,h⟩
  have s : Raw.At D.ports n (D.port i) := D.occ_at i
  rw [D.toPoint_at s]
  exact (D.fromPoint_occ i).1

theorem joint_right (y : D.Point) (hy : y ∈ D.vertices) :
    D.toPoint (D.fromPoint y) = y := by
  induction y using Quot.inductionOn with
  | _ u => exact D.encode_supported ((D.point_mem_iff u).mp hy)

/-- A genuine equivalence to the original supported vertices. -/
def cornerEquiv : D.Joint ≃ ↥D.vertices where
  toFun := D.toSupported
  invFun := D.fromSupported
  left_inv := D.joint_left
  right_inv y := Subtype.ext (D.joint_right y.val y.property)

theorem toPoint_injective : Function.Injective D.toPoint :=
  Function.LeftInverse.injective D.joint_left

/-- Exact kernel at arbitrary raw vertices, before passing to the quotient. -/
theorem splice_iff (v w : Raw.Vertex D.ports) :
    Relation.EqvGen D.Splice v w ↔ D.rawPoint v = D.rawPoint w := by
  constructor
  · intro h
    exact congrArg D.toPoint (Quot.eqvGen_sound h)
  intro h
  exact Quot.eqvGen_exact (D.toPoint_injective (a₁ := D.project v) (a₂ := D.project w) h)

/-- On supported representatives the original equivalence relation is
exactly equality after encoding in the corner quotient. -/
theorem tie_iff {u v : Option (Port f)} (hu : D.Used u) (hv : D.Used v) :
    Relation.EqvGen D.Tie u v ↔ D.encode u = D.encode v := by
  constructor
  · intro h
    exact congrArg D.fromPoint (Quot.eqvGen_sound h)
  intro h
  have eq : D.point u = D.point v :=
    (D.encode_supported hu).symm.trans ((congrArg D.toPoint h).trans (D.encode_supported hv))
  exact Quot.eqvGen_exact eq

theorem exact_support (y : D.Point) : y ∈ D.vertices ↔ ∃! z : D.Joint, D.toPoint z = y := by
  constructor
  · intro h
    exact ⟨D.fromPoint y,D.joint_right y h,fun z he =>
      D.toPoint_injective (he.trans (D.joint_right y h).symm)⟩
  rintro ⟨z,rfl,_⟩
  exact D.toPoint_mem z

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
