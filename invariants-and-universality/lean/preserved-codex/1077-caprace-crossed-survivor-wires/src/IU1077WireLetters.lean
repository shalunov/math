import IU1077WirePositions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

def wireHue (k : ℕ) : Hue := if k % 2 = 0 then .raw else .bank

theorem wireHue_even (k : ℕ) : wireHue (2*k) = .raw := by
  unfold wireHue
  split
  · rfl
  omega

theorem wireHue_odd (k : ℕ) : wireHue (2*k+1) = .bank := by
  unfold wireHue
  split
  · omega
  rfl

theorem wireHue_alternates (k : ℕ) : wireHue k ≠ wireHue (k+1) := by
  unfold wireHue
  split_ifs <;> first | omega | exact fun h => by cases h

theorem wireHue_other {k : ℕ} {c : Hue} (h : c ≠ wireHue (k+1)) : c = wireHue k := by
  have ne := wireHue_alternates k
  cases c <;> cases h₁ : wireHue k <;> cases h₂ : wireHue (k+1) <;>
    rw [h₁,h₂] at ne <;> rw [h₂] at h <;> first | exact (ne rfl).elim | exact (h rfl).elim

/-- Both lists come from the same unique pair certificate. -/
theorem wire_letter_hue (s : D.Survivor) (k : ℕ) (hk : k < (D.routeWord s).length) :
    (D.routeWord s)[k].1 = wireHue k := by
  have len := D.wire_odd s
  have read := D.stage_read s.val
  have slot : (D.returnWord s.val)[k]? = some (D.routeWord s)[k] :=
    List.getElem?_eq_getElem hk
  by_cases even : k % 2 = 0
  · have pos : k / 2 ≤ D.bankHops s.val := by omega
    have he := read.2.1 _ pos
    rw [show 2*(k/2) = k by omega,slot] at he
    rw [Option.some.inj he]
    exact (show wireHue k = .raw by simp [wireHue,even]).symm
  have pos : k / 2 < D.bankHops s.val := by omega
  have he := (read.2.2 _ pos).1
  rw [show 2*(k/2)+1 = k by omega,slot] at he
  rw [Option.some.inj he]
  exact (show wireHue k = .bank by simp [wireHue,even]).symm

theorem wire_stroke (s : D.Survivor) (k : ℕ) (hk : k < (D.routeWord s).length) :
    D.Stroke (wireHue k) (D.wireAt s k hk.le) (D.wireAt s (k+1) hk) := by
  have e := (D.route_step_read s k hk).1
  have dest : D.wireAt s (k+1) hk = (D.routeWord s)[k].2 := by
    simp only [wireAt,routeOcc,List.getElem_cons_succ,List.getElem_map]
  rw [dest,← D.wire_letter_hue s k hk]
  exact e

theorem wire_adjacent (s : D.Survivor) (k : ℕ) (hk : k < (D.routeWord s).length) :
    D.RawBank (D.wireAt s k hk.le) (D.wireAt s (k+1) hk) := by
  have e := D.wire_stroke s k hk
  cases h : wireHue k <;> rw [h] at e
  · exact .inl e
  exact .inr e

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
