import IU1077ReturnTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem return_dest (a : D.Address) (k : ℕ) (hk : k < D.bankHops a) :
    ((D.returnWord a).map Prod.snd)[2*k+1]? = some (D.stage a (k+1)) := by
  rw [List.getElem?_map,((D.stage_read a).2.2 k hk).1]
  rfl

theorem return_last (a : D.Address) :
    ((D.returnWord a).map Prod.snd)[2 * D.bankHops a]? = some (D.site (D.pair a)) := by
  rw [List.getElem?_map,(D.stage_read a).2.1 _ le_rfl,(D.stage_read a).1]
  rfl

/-- No earlier bank destination can be the final occurrence. This uses
the original Nodup certificate for the literal sequence of destinations. -/
theorem stage_interior (a : D.Address) (k : ℕ) (hk : k < D.bankHops a) :
    D.stage a (k+1) ≠ D.site (D.pair a) ∧ D.StemOcc (D.stage a (k+1)) ∧
    ¬ D.FreeOcc (D.stage a (k+1)) := by
  obtain ⟨_,_,_,nd,_,inside⟩ := D.returnWord_read a
  have nod := (List.nodup_cons.mp nd).2
  have mem := List.mem_of_getElem? (D.return_dest a k hk)
  have ne : D.stage a (k+1) ≠ D.site (D.pair a) := by
    intro h
    obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp (D.return_dest a k hk)
    obtain ⟨_,hl⟩ := List.getElem?_eq_some_iff.mp (D.return_last a)
    have e := nod.getElem_inj_iff.mp (he.trans (h.trans hl.symm))
    omega
  have stem := inside _ mem ne
  exact ⟨ne,stem,fun h => (D.B_stem _).mpr stem ((D.B_free _).mpr h)⟩

theorem stage_exit (a : D.Address) :
    D.stage a (D.returnIndex a) = D.site (D.pair a) := by
  rw [returnIndex,D.stage_next,(D.J_read _).1,(D.stage_read a).1,D.B_site]

theorem stage_early (a : D.Address) (k : ℕ) (hk : 0 < k) (lt : k < D.returnIndex a) :
    D.StemOcc (D.stage a k) ∧ ¬ D.FreeOcc (D.stage a k) := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k => exact (D.stage_interior a k (Nat.lt_of_succ_lt_succ lt)).2

theorem stage_free_iff (a : D.Address) (k : ℕ) (hk : k ≤ D.returnIndex a) :
    D.FreeOcc (D.stage a k) ↔ k = 0 ∨ k = D.returnIndex a := by
  constructor
  · intro h
    by_contra bad
    exact (D.stage_early a k (by omega) (by omega)).2 h
  rintro (rfl|rfl)
  · exact D.site_free a
  rw [D.stage_exit]
  exact D.site_free _

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
