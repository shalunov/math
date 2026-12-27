import IU1077BankColours
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- States are precisely reachable occurrences immediately after a raw step. -/
abbrev Reached (i : D.Occ) := {j : D.Occ // ∃ w, D.Chain i w j}
def Advance (j l : D.Occ) := ∃ k, D.BankStep j k ∧ D.RawStep k l

variable {D} {i j k l : D.Occ}

theorem Advance.predecessor (s : D.Advance j l) (t : D.Advance k l) : j = k := by
  obtain ⟨u,e,d⟩ := s
  obtain ⟨v,e',d'⟩ := t
  have he := d.symm.unique d'.symm
  subst v
  exact e.symm.unique e'.symm

theorem Advance.successor (s : D.Advance i j) (t : D.Advance i k) : j = k := by
  obtain ⟨u,e,d⟩ := s
  obtain ⟨v,e',d'⟩ := t
  have he := e.unique e'
  subst v
  exact d.unique d'

theorem FreeOcc.no_incoming (hi : D.FreeOcc i) (d : D.RawStep i j)
    (k : D.Occ) : ¬ D.Advance k j := by
  rintro ⟨u,e,s⟩
  have he := d.symm.unique s.symm
  subst u
  exact hi k e.symm

theorem continue_if_stem (u : D.Reached i) (hn : ¬ D.FreeOcc u.val) :
    ∃ v : D.Reached i, D.Advance u.val v.val := by
  have hs : ∃ k, D.BankStep u.val k := by
    by_contra hh
    exact hn (fun k e => hh ⟨k,e⟩)
  obtain ⟨k,e⟩ := hs
  obtain ⟨v,d,_⟩ := D.raw_total k
  obtain ⟨w,p⟩ := u.property
  exact ⟨⟨v,_,p.append e d⟩,k,e,d⟩

/-- A nonterminating component from a survivor would give an injective
endomap of the finite reachable states missing the initial raw neighbour.
No assertion is made about components supported only on stems. -/
theorem FreeOcc.terminates (hi : D.FreeOcc i) : ∃ v : D.Reached i, D.FreeOcc v.val := by
  by_contra fail
  have step (u : D.Reached i) : ∃ v : D.Reached i, D.Advance u.val v.val :=
    continue_if_stem u (fun h => fail ⟨u,h⟩)
  choose next hn using step
  have inj : Function.Injective next := by
    intro u v eq
    have huv := hn u
    rw [eq] at huv
    exact Subtype.ext (huv.predecessor (hn v))
  obtain ⟨j,d,_⟩ := D.raw_total i
  let start : D.Reached i := ⟨j,_,.first d⟩
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj start
  have he := hn v
  rw [hv] at he
  exact hi.no_incoming d v.val he

variable (D)
theorem pairing_path (a : D.Address) :
    ∃ w, D.Chain (D.site a) w (D.site (D.pair a)) := by
  obtain ⟨⟨j,w,p⟩,hj⟩ := (D.site_free a).terminates
  obtain ⟨b,hb,_⟩ := (D.free_iff_site j).mp hj
  subst j
  rw [← p.identifies]
  exact ⟨w,p⟩

theorem pairing_iff (a b : D.Address) :
    (∃ w, D.Chain (D.site a) w (D.site b)) ↔ b = D.pair a := by
  constructor
  · rintro ⟨_,p⟩
    exact p.identifies
  rintro rfl
  exact D.pairing_path a

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
