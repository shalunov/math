import IU1077TieWalk
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The two extra generators on the existing raw vertex quotient.
The final allowed offset is the start of the turned exterior. -/
inductive Splice : Raw.Vertex D.ports → Raw.Vertex D.ports → Prop
  | base (n : ℕ) : n ≤ D.faces.length →
      Splice (Raw.corner D.ports 0) (Raw.corner D.ports (D.offset n))
  | stem (i j : D.Occ) : D.bankMate i = some j →
      Splice (Raw.corner D.ports i.val) (Raw.corner D.ports (j.val+1))

abbrev Joint := Quot D.Splice
def project : Raw.Vertex D.ports → D.Joint := Quot.mk _
def joint (n : ℕ) := D.project (Raw.corner D.ports n)

theorem joint_wrap : D.joint D.ports.length = D.joint 0 :=
  congrArg D.project (Raw.wrap _)

theorem joint_offset {n : ℕ} (h : n ≤ D.faces.length) :
    D.joint (D.offset n) = D.joint 0 := (Quot.sound (Splice.base n h)).symm

theorem joint_stem {i j : D.Occ} (e : D.bankMate i = some j) :
    D.joint i.val = D.joint (j.val+1) ∧ D.joint (i.val+1) = D.joint j.val :=
  ⟨Quot.sound (Splice.stem i j e),
    (Quot.sound (Splice.stem j i (D.bank_partial i j e).2)).symm⟩

theorem joint_raw {i j : ℕ} {a : Port f} (s : Raw.At D.ports i a)
    (t : Raw.At D.ports j (mate a)) :
    D.joint i = D.joint (j+1) ∧ D.joint (i+1) = D.joint j :=
  ⟨congrArg D.project (Raw.joined s t),congrArg D.project (Raw.joined_rev s t)⟩

theorem joint_represent (z : D.Joint) : ∃ n ≤ D.ports.length, z = D.joint n := by
  induction z using Quot.inductionOn with
  | _ y =>
    obtain ⟨n,hn,rfl⟩ := Raw.represent y
    exact ⟨n,hn,rfl⟩

/-- Read first on raw vertices. Raw compatibility is obtained from the
actual walk, before imposing the extra identifications. -/
def rawPoint : Raw.Vertex D.ports → D.Point := Raw.descend D.cut_compatible

theorem rawPoint_corner {n : ℕ} (h : n ≤ D.ports.length) :
    D.rawPoint (Raw.corner D.ports n) = D.cutPoint n :=
  Raw.descend_corner D.cut_compatible h

theorem rawPoint_occ (i : D.Occ) :
    D.rawPoint (Raw.corner D.ports i.val) = D.tail (D.reading i) ∧
    D.rawPoint (Raw.corner D.ports (i.val+1)) = D.tip (D.reading i) := by
  rw [D.rawPoint_corner i.isLt.le,D.rawPoint_corner i.isLt,
    D.cut_before (D.occ_at i),D.cut_after (D.occ_at i)]
  exact ⟨rfl,rfl⟩

theorem splice_sound {v w : Raw.Vertex D.ports} (s : D.Splice v w) :
    D.rawPoint v = D.rawPoint w := by
  cases s with
  | base n hn =>
    rw [D.rawPoint_corner (Nat.zero_le _),D.rawPoint_corner (D.offset_le n hn),
      D.cut_zero,D.cut_offset]
  | stem i j e =>
    have rev := ((D.bank_some i j).mp e).reverses
    rw [(D.rawPoint_occ i).1,(D.rawPoint_occ j).2,rev,D.tip_reverse]

def toPoint : D.Joint → D.Point := Quot.lift D.rawPoint (fun _ _ e => D.splice_sound e)

theorem toPoint_joint {n : ℕ} (h : n ≤ D.ports.length) :
    D.toPoint (D.joint n) = D.cutPoint n := D.rawPoint_corner h

theorem toPoint_mem (z : D.Joint) : D.toPoint z ∈ D.vertices := by
  obtain ⟨n,hn,rfl⟩ := D.joint_represent z
  rw [D.toPoint_joint hn]
  exact D.cut_supported n

def toSupported (z : D.Joint) : ↥D.vertices := ⟨D.toPoint z,D.toPoint_mem z⟩

theorem toPoint_root : D.toPoint (D.joint 0) = D.root :=
  (D.toPoint_joint (Nat.zero_le _)).trans D.cut_zero

theorem toPoint_at {n : ℕ} {a : Port f} (h : Raw.At D.ports n a) :
    D.toPoint (D.joint n) = D.point (some a) :=
  (D.toPoint_joint h.lt.le).trans (D.cut_before h)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
