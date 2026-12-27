import IU1077RouteWords
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable {D} {i j k l z y : D.Occ} {w : List (Hue × D.Occ)}

theorem Follows.terminal_mem (p : D.Follows i w j) : j ∈ i :: w.map Prod.snd := by
  induction w generalizing i with
  | nil => exact List.mem_singleton.mpr (Eq.symm p)
  | cons e w ih =>
    obtain ⟨c,k⟩ := e
    exact List.mem_cons_of_mem _ (ih p.2)

/-- Each visited occurrence has its raw successor in the history.
Every internal occurrence also has its bank successor there. -/
theorem Chain.neighbor_mem (p : D.Chain i w j) (hz : z ∈ i :: w.map Prod.snd)
    {c : Hue} (e : D.Stroke c z y)
    (h : c = .bank → z ≠ i ∧ z ≠ j) : y ∈ i :: w.map Prod.snd := by
  induction p with
  | @first j d =>
    simp only [List.map_singleton,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    cases c with
    | raw =>
      rcases hz with rfl|rfl
      · exact .inr (e.unique d)
      exact .inl (e.unique d.symm)
    | bank => exact (hz.elim (h rfl).1 (h rfl).2).elim
  | @append w j k l p b d ih =>
    have ht : j ∈ i :: w.map Prod.snd := p.follows.terminal_mem
    have layout : i :: (w ++ [(Hue.bank,k),(Hue.raw,l)]).map Prod.snd =
        (i :: w.map Prod.snd) ++ [k,l] := by rw [List.map_append]; rfl
    rw [layout,List.mem_append] at hz ⊢
    have mem (q : D.Occ) : q ∈ [k,l] ↔ q = k ∨ q = l := by rw [List.mem_cons,List.mem_singleton]
    rw [mem] at hz ⊢
    rcases hz with old|rfl|rfl
    · cases c with
      | raw => exact .inl (ih old (by intro he; cases he))
      | bank =>
        by_cases eq : z = j
        · subst z
          exact .inr (.inl (e.unique b))
        exact .inl (ih old (fun _ => ⟨(h rfl).1,eq⟩))
    · cases c with
      | raw => exact .inr (.inr (e.unique d))
      | bank =>
        have eq : y = j := e.unique b.symm
        exact .inl (eq.symm ▸ ht)
    cases c with
    | raw => exact .inr (.inl (e.unique d.symm))
    | bank => exact ((h rfl).2 rfl).elim

variable (D)
theorem route_start (s : D.Survivor) : D.site s.val ∈ D.routeOcc s :=
  List.mem_cons_self ..

theorem route_finish (s : D.Survivor) : D.site (D.pair s.val) ∈ D.routeOcc s :=
  (D.route_spec s).1.terminal_mem

theorem route_closed (s : D.Survivor) {c : Hue} (hz : z ∈ D.routeOcc s)
    (e : D.Stroke c z y) : y ∈ D.routeOcc s := by
  apply (D.route_chain s).neighbor_mem hz e
  rintro rfl
  constructor
  · rintro rfl
    exact D.site_free _ _ e
  rintro rfl
  exact D.site_free _ _ e

theorem route_step_iff (s : D.Survivor) {c : Hue} (e : D.Stroke c z y) :
    z ∈ D.routeOcc s ↔ y ∈ D.routeOcc s :=
  ⟨fun h => D.route_closed s h e,fun h => D.route_closed s h e.symm⟩

/-- A single common occurrence propagates backwards to the initial
site by following the actual colored neighbors. -/
theorem route_back (s : D.Survivor) (p : D.Follows i w j)
    (hz : z ∈ i :: w.map Prod.snd) (hs : z ∈ D.routeOcc s) : i ∈ D.routeOcc s := by
  induction w generalizing i with
  | nil => exact (List.mem_singleton.mp hz) ▸ hs
  | cons e w ih =>
    obtain ⟨c,k⟩ := e
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hs
    exact (D.route_step_iff s (c := c) (z := i) (y := k) p.1).mpr (ih p.2 hz)

theorem common_occurrence {s t : D.Survivor}
    (hs : z ∈ D.routeOcc s) (ht : z ∈ D.routeOcc t) : s = t := by
  have h := D.route_back t (D.route_spec s).1 hs ht
  rcases D.route_free t h (D.site_free s.val) with e|e
  · exact Subtype.ext (D.site_injective e)
  exact (D.survivor_not_reverse s t (D.site_injective e)).elim

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
