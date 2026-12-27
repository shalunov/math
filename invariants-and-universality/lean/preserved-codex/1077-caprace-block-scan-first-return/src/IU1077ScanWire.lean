import IU1077ScanHistory
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

open scoped Classical

/-- Orient the frozen route from the supplied address, reversing its
occurrence order precisely when the other end was chosen as survivor. -/
def scanSurvivor (a : D.Address) : D.Survivor := (D.pair_orientation a).exists.choose

theorem scan_orientation (a : D.Address) :
    a = (D.scanSurvivor a).val ∨ a = D.pair (D.scanSurvivor a).val :=
  (D.pair_orientation a).exists.choose_spec

def wireLength (a : D.Address) := (D.routeWord (D.scanSurvivor a)).length

theorem scan_wire_odd (a : D.Address) :
    D.wireLength a = 2 * D.bankHops (D.scanSurvivor a).val + 1 :=
  D.wire_odd _

def orientedAt (a : D.Address) (k : ℕ) (hk : k ≤ D.wireLength a) : D.Occ :=
  if a = (D.scanSurvivor a).val then D.wireAt (D.scanSurvivor a) k hk
  else D.wireAt (D.scanSurvivor a) (D.wireLength a - k) (Nat.sub_le ..)

theorem oriented_start (a : D.Address) :
    D.orientedAt a 0 (Nat.zero_le _) = D.site a := by
  unfold orientedAt
  split
  · rename_i h
    exact (D.wireAt_start _).trans (congrArg D.site h.symm)
  rename_i h
  have e := (D.scan_orientation a).resolve_left h
  exact (D.wireAt_end _).trans (congrArg D.site e.symm)

theorem oriented_end (a : D.Address) :
    D.orientedAt a (D.wireLength a) le_rfl = D.site (D.pair a) := by
  unfold orientedAt
  split
  · rename_i h
    exact (D.wireAt_end _).trans (congrArg (fun d => D.site (D.pair d)) h.symm)
  rename_i h
  have e := (D.scan_orientation a).resolve_left h
  have hp : D.pair a = (D.scanSurvivor a).val :=
    (congrArg D.pair e).trans (D.matching.1 _)
  have atZero : D.wireLength a - D.wireLength a = 0 := Nat.sub_self _
  rw [hp]
  simp only [atZero]
  exact D.wireAt_start _

theorem oriented_stroke (a : D.Address) (k : ℕ) (hk : k < D.wireLength a) :
    D.Stroke (wireHue k) (D.orientedAt a k hk.le) (D.orientedAt a (k+1) hk) := by
  unfold orientedAt
  split
  · exact D.wire_stroke _ k hk
  have lt : D.wireLength a - (k+1) < D.wireLength a := by omega
  have step := (D.wire_stroke (D.scanSurvivor a) _ lt).symm
  have odd := D.scan_wire_odd a
  have col : wireHue (D.wireLength a - (k+1)) = wireHue k := by
    unfold wireHue
    rw [show (D.wireLength a - (k+1)) % 2 = k % 2 by omega]
  have eq : D.wireLength a - k = D.wireLength a - (k+1) + 1 := by omega
  rw [col] at step
  simp only [eq]
  exact step

def orientedWire (a : D.Address) (k : Fin (D.wireLength a + 1)) : D.Occ × Bool :=
  (D.orientedAt a k.val (Nat.le_of_lt_succ k.isLt),wireParity k.val)

theorem scan_wire_start (a : D.Address) : D.orientedWire a 0 = (D.site a,false) :=
  Prod.ext (D.oriented_start a) rfl

theorem scan_wire_end (a : D.Address) :
    D.orientedWire a (Fin.last (D.wireLength a)) = (D.site (D.pair a),true) := by
  apply Prod.ext
  · exact D.oriented_end a
  change wireParity (D.wireLength a) = true
  rw [D.scan_wire_odd,wireParity_odd]

theorem scan_wire_step (a : D.Address) (k : ℕ) (hk : k < D.wireLength a) :
    D.Crossed (D.orientedWire a ⟨k,by omega⟩) (D.orientedWire a ⟨k+1,by omega⟩) := by
  change D.Crossed (D.orientedAt a k hk.le,wireParity k) (D.orientedAt a (k+1) hk,wireParity (k+1))
  rw [wireParity_next]
  exact (D.crossed_stroke (D.oriented_stroke a k hk) _).1

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
