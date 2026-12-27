import IU1077TieSupport
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Use the sole position of each supported port. The default value for an
unsupported port is never used by a Tie generator. -/
def locate (a : Port f) : D.Joint := by
  classical
  exact if h : a ∈ D.ports then D.joint (List.get_of_mem h).choose.val else D.joint 0

def encode : Option (Port f) → D.Joint
  | none => D.joint 0
  | some a => D.locate a

theorem unique_port {a : Port f} (ha : a ∈ D.ports) : ∃! i : D.Occ, D.port i = a := by
  obtain ⟨i,hi⟩ := List.get_of_mem ha
  exact ⟨i,hi,fun _ h => D.port_injective (h.trans hi.symm)⟩

theorem encode_occ (i : D.Occ) : D.encode (some (D.port i)) = D.joint i.val := by
  rw [encode,locate]
  split
  · rename_i h
    rw [D.port_injective (show D.port (List.get_of_mem h).choose = D.port i from
      (List.get_of_mem h).choose_spec)]
  rename_i h
  exact (h (D.occ_at i).mem).elim

theorem encode_at {n : ℕ} {a : Port f} (s : Raw.At D.ports n a) :
    D.encode (some a) = D.joint n := by
  have he := D.encode_occ (D.atOccurrence s)
  rw [D.read_occurrence] at he
  exact he

theorem encode_after {n : ℕ} {a : Port f} (s : Raw.At D.ports n a) :
    D.encode (some (mate a)) = D.joint (n+1) := by
  obtain ⟨j,t,_⟩ := Raw.opposite_exists D.sewn s
  exact (D.encode_at t).trans (D.joint_raw s t).2.symm

/-- Both ends of a rendered opposite occurrence, read in the original
orientation. The first equality uses the other endpoint of the raw seam. -/
theorem encode_turned {n : ℕ} {a : Port f} (s : Raw.At D.ports n (mate a)) :
    D.encode (some a) = D.joint (n+1) ∧ D.encode (some (mate a)) = D.joint n := by
  obtain ⟨i,t,_⟩ := Raw.opposite_exists D.sewn s
  rw [mate_mate] at t
  exact ⟨(D.encode_at t).trans (D.joint_raw t s).1,D.encode_at s⟩

theorem encode_supported {u : Option (Port f)} (hu : D.Used u) :
    D.toPoint (D.encode u) = D.point u := by
  cases u with
  | none => exact D.toPoint_root
  | some a =>
    obtain ⟨i,rfl,_⟩ := D.unique_port (a := a) hu
    rw [D.encode_occ]
    exact D.toPoint_at (D.occ_at i)

variable {D} {a b : Port f}

/-- Parallel and opposite welds are exactly the two endpoint equations
of the same absolute bank chord. -/
theorem Bank.encoded (e : D.Bank a b) :
    D.encode (some a) = D.encode (some b) ∧
    D.encode (some (mate a)) = D.encode (some (mate b)) := by
  obtain ⟨i,j,h,hi,hj⟩ := e.realized
  have s := D.occ_at i
  have t := D.occ_at j
  rw [hi] at s
  rw [hj] at t
  have r := D.encode_turned t
  rw [D.encode_at s,r.1,D.encode_after s,r.2]
  exact D.joint_stem h

theorem Weld.encoded (e : D.Weld a b) : D.encode (some a) = D.encode (some b) := by
  cases e with
  | parallel h => exact h.encoded.1
  | opposite h => exact h.encoded.2

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
