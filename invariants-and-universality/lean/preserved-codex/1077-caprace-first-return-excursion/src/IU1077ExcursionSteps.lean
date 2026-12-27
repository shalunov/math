import IU1077ExcursionCuts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- At internal times 2k and 2k+1 visit the actual iterate and its T turn.
The last slot is the successor of the first free return. -/
def itinerary (a : D.Address) (p : Fin (2 * D.returnIndex a + 1)) : D.Occ :=
  if p.val = 2 * D.returnIndex a then D.site (D.rho a)
  else if p.val % 2 = 0 then D.stage a (p.val / 2) else D.T (D.stage a (p.val / 2))

theorem itinerary_even (a : D.Address) (k : ℕ) (hk : k < D.returnIndex a) :
    D.itinerary a ⟨2*k,by omega⟩ = D.stage a k := by
  simp only [itinerary,ite_eq_right (show 2*k ≠ 2 * D.returnIndex a by omega),
    ite_eq_left (show 2*k % 2 = 0 by omega),show 2*k / 2 = k by omega]

theorem itinerary_odd (a : D.Address) (k : ℕ) (hk : k < D.returnIndex a) :
    D.itinerary a ⟨2*k+1,by omega⟩ = D.T (D.stage a k) := by
  simp only [itinerary,ite_eq_right (show 2*k+1 ≠ 2 * D.returnIndex a by omega),
    ite_eq_right (show (2*k+1) % 2 ≠ 0 by omega),show (2*k+1) / 2 = k by omega]

theorem itinerary_start (a : D.Address) :
    D.itinerary a 0 = D.site a := D.itinerary_even a 0 (Nat.succ_pos _)

theorem itinerary_end (a : D.Address) :
    D.itinerary a (Fin.last (2 * D.returnIndex a)) = D.site (D.rho a) := by
  simp only [itinerary,Fin.val_last,ite_true]

theorem itinerary_internal (a : D.Address) (k : ℕ) (hk : k < D.bankHops a) :
    let i := D.stage a k
    let j := D.rawMate i
    let v := D.itinerary a ⟨2*(k+1),by unfold returnIndex; omega⟩
    D.StemOcc j ∧ D.bankMate j = some v ∧ D.Stroke .bank j v ∧
    D.J i = v ∧ D.normalBefore (D.T i) = D.normalBefore v ∧
    D.OccurrenceMove i (D.T i) ∧ D.OccurrenceMove (D.T i) v ∧
    (D.T i = v ↔ ∃ u : D.Face, ∃ t : D.Along u, j = D.rearPos u t ∧ t.val = 0) := by
  dsimp only
  rw [D.itinerary_even a (k+1) (Nat.succ_lt_succ hk)]
  have h := ((D.stage_read a).2.2 k hk).2
  exact ⟨(D.turn_bank h).1,h,(D.turn_bank h).2⟩

theorem itinerary_terminal (a : D.Address) :
    let i := D.stage a (D.bankHops a)
    let j := D.rawMate i
    let v := D.itinerary a (Fin.last (2 * D.returnIndex a))
    j = D.site (D.pair a) ∧ D.FreeOcc j ∧ D.bankMate j = none ∧ D.J i = j ∧
    v = D.site (D.sigma (D.pair a)) ∧ D.normalBefore (D.T i) = D.normalBefore v ∧
    D.OccurrenceMove i (D.T i) ∧ D.OccurrenceMove (D.T i) v := by
  dsimp only
  rw [D.itinerary_end,D.rho_apply]
  have e := (D.stage_read a).1
  obtain ⟨free,none,h,t⟩ := D.turn_free e
  exact ⟨e,free,none,h.trans e.symm,rfl,t⟩

theorem itinerary_turn (a : D.Address) (k : ℕ) (hk : k < D.returnIndex a) :
    let u := D.itinerary a ⟨2*k,by omega⟩
    let t := D.itinerary a ⟨2*k+1,by omega⟩
    let v := D.itinerary a ⟨2*(k+1),by omega⟩
    u = D.stage a k ∧ t = D.T u ∧ D.normalBefore t = D.normalBefore v ∧
      D.OccurrenceMove u t ∧ D.OccurrenceMove t v := by
  dsimp only
  rw [D.itinerary_even a k hk,D.itinerary_odd a k hk]
  refine ⟨rfl,rfl,?_⟩
  by_cases h : k < D.bankHops a
  · obtain ⟨_,_,_,_,cut,hturn,sw,_⟩ := D.itinerary_internal a k h
    exact ⟨cut,hturn,sw⟩
  have he : k = D.bankHops a := by unfold returnIndex at hk; omega
  subst k
  exact (D.itinerary_terminal a).2.2.2.2.2

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
