import IU1077ScanWire
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- During the scan the starting occurrence is marked after. Each
subsequent flag records arrival before the next physical occurrence.
These are steps of blockNext, with no equality of intervening cuts. -/
def scanFlag (a : D.Address) (k : Fin (D.scanTime a + 1)) : D.Occ × Bool :=
  (D.scanHistory a k,decide (k.val = 0))

theorem scanFlag_start (a : D.Address) : D.scanFlag a 0 = (D.site a,true) := rfl

theorem scanFlag_end (a : D.Address) :
    D.scanFlag a (Fin.last (D.scanTime a)) = (D.site (D.sigma a),false) := by
  apply Prod.ext
  · exact D.scan_finish a
  change decide (D.scanTime a = 0) = false
  exact decide_eq_false (Nat.ne_of_gt (D.scanTime_pos a))

theorem scanFlag_step (a : D.Address) (k : ℕ) (hk : k < D.scanTime a) :
    D.scanFlag a ⟨k+1,by omega⟩ = (D.blockNext (D.scanFlag a ⟨k,by omega⟩).1,false) :=
  Prod.ext (D.scan_step a k) rfl

/-- The last crossed flag and first scan flag are the same occurrence
on the same side. The given address can point either way on the wire. -/
theorem scan_join (a : D.Address) :
    D.orientedWire a (Fin.last (D.wireLength a)) = D.scanFlag (D.pair a) 0 ∧
    Relation.EqvGen D.Crossed (D.orientedWire a 0) (D.scanFlag (D.pair a) 0) := by
  rw [D.scan_wire_end,D.scan_wire_start,D.scanFlag_start]
  exact ⟨rfl,(D.wire_before_after a).1⟩

abbrev BoundaryIndex (a : D.Address) :=
  Fin (D.wireLength a + D.scanTime (D.pair a) + 1)

def boundaryRun (a : D.Address) (p : D.BoundaryIndex a) : D.Occ × Bool :=
  if h : p.val ≤ D.wireLength a then D.orientedWire a ⟨p.val,by omega⟩
  else D.scanFlag (D.pair a) ⟨p.val - D.wireLength a,by have := p.isLt; omega⟩

theorem boundary_wire (a : D.Address) (k : ℕ) (hk : k ≤ D.wireLength a) :
    D.boundaryRun a ⟨k,by omega⟩ = D.orientedWire a ⟨k,by omega⟩ := by
  simp only [boundaryRun,dite_eq_left hk]

theorem boundary_scan (a : D.Address) (k : ℕ) (hk : k ≤ D.scanTime (D.pair a)) :
    D.boundaryRun a ⟨D.wireLength a + k,by omega⟩ =
      D.scanFlag (D.pair a) ⟨k,by omega⟩ := by
  cases k with
  | zero => exact (D.boundary_wire a _ le_rfl).trans (D.scan_join a).1
  | succ k =>
    have lt : ¬ D.wireLength a + (k+1) ≤ D.wireLength a := by omega
    simp only [boundaryRun,dite_eq_right lt,Nat.add_sub_cancel_left]

theorem boundary_start (a : D.Address) :
    D.boundaryRun a 0 = (D.site a,false) :=
  (D.boundary_wire a 0 (Nat.zero_le _)).trans (D.scan_wire_start a)

theorem boundary_join (a : D.Address) :
    D.boundaryRun a ⟨D.wireLength a,by omega⟩ = (D.site (D.pair a),true) :=
  (D.boundary_wire a _ le_rfl).trans (D.scan_wire_end a)

theorem boundary_end (a : D.Address) :
    D.boundaryRun a (Fin.last (D.wireLength a + D.scanTime (D.pair a))) =
      (D.site (D.rho a),false) :=
  (D.boundary_scan a _ le_rfl).trans (D.scanFlag_end (D.pair a))

theorem boundary_crossing (a : D.Address) (k : ℕ) (hk : k < D.wireLength a) :
    D.Crossed (D.boundaryRun a ⟨k,by omega⟩) (D.boundaryRun a ⟨k+1,by omega⟩) := by
  rw [D.boundary_wire a k hk.le,D.boundary_wire a (k+1) hk]
  exact D.scan_wire_step a k hk

theorem boundary_advance (a : D.Address) (k : ℕ) (hk : k < D.scanTime (D.pair a)) :
    D.boundaryRun a ⟨D.wireLength a + (k+1),by omega⟩ =
      (D.blockNext (D.boundaryRun a ⟨D.wireLength a + k,by omega⟩).1,false) := by
  rw [D.boundary_scan a (k+1) hk,D.boundary_scan a k hk.le]
  exact D.scanFlag_step (D.pair a) k hk

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
