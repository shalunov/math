import IU1077AttachedFaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1077.Cap.Development.Incidence
variable {G : Type} [Group G] {f : E →* G}
namespace Sewing


/-- Cut banks are traversed in opposite orders. A port on either
bank continues across the stem to the mate of the other bank's port.
A side on a triangle or on the exterior terminates the route. -/
abbrev Entry (f : E →* G) := Port f × Option (Port f)
def terminal (a : Port f) : Entry f := (a,none)
def depart (u : Port f × Port f) : Entry f := (u.1,some u.2)
def returnVia (u : Port f × Port f) : Entry f := (mate u.2,some (mate u.1))

variable {x : Node f} {r : List (Dart f)} {P : PreDiagram f x r}

def table (a : MarkedFace f x) :=
  (a.front.zip a.rear).map depart ++ a.rim.map terminal ++
  (a.front.zip a.rear).reverse.map returnVia

theorem table_keys (a : MarkedFace f x) : (table a).map Prod.fst = a.contour := by
  have h := congrArg List.length (a.front_label.trans a.rear_label.symm)
  simp only [labels,List.length_map] at h
  have hf : ((a.front.zip a.rear).map depart).map Prod.fst = a.front := by
    rw [List.map_map]; exact List.map_fst_zip h.le
  have hb : ((a.front.zip a.rear).reverse.map returnVia).map Prod.fst = turn a.rear := by
    rw [List.map_map]
    have he : (a.front.zip a.rear).map Prod.snd = a.rear := List.map_snd_zip h.ge
    exact (show _ = turn ((a.front.zip a.rear).map Prod.snd) by
      simp only [turn,List.map_reverse,List.map_map]; rfl).trans (congrArg turn he)
  have ht : (a.rim.map terminal).map Prod.fst = a.rim := by
    rw [List.map_map]; exact List.map_id _
  rw [table,List.map_append,List.map_append,hf,hb,ht]; rfl

namespace Pattern
variable (D : Pattern P)

def entries := D.faces.flatMap table ++ (turn D.boundary).map terminal
def ends := D.faces.flatMap MarkedFace.rim ++ turn D.boundary

theorem entries_keys : D.entries.map Prod.fst = D.ports := by
  have ht : ((turn D.boundary).map terminal).map Prod.fst = turn D.boundary := by
    rw [List.map_map]; exact List.map_id _
  rw [entries,List.map_append,ht,List.map_flatMap]
  simp only [table_keys]; rfl

theorem functional {a : Port f} {b c : Option (Port f)}
    (h : (a,b) ∈ D.entries) (k : (a,c) ∈ D.entries) : b = c := by
  have hn : (D.entries.map Prod.fst).Nodup := D.entries_keys.symm ▸ D.sewn.distinct
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hn h k rfl)

theorem front_entry {D : Pattern P} {a b : Port f} (h : D.Bank a b) :
    (a,some b) ∈ D.entries := by
  obtain ⟨u,hu,hb⟩ := h
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨u,hu,List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hb,rfl⟩))⟩)

theorem rear_entry {D : Pattern P} {a b : Port f} (h : D.Bank a b) :
    (mate b,some (mate a)) ∈ D.entries := by
  obtain ⟨u,hu,hb⟩ := h
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨u,hu,List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_reverse.mpr hb,rfl⟩)⟩)

theorem end_entry {a} (h : a ∈ D.ends) : (a,none) ∈ D.entries := by
  rcases List.mem_append.mp h with ha|ha
  · obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp ha
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨u,hu,List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hb,rfl⟩))⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ha,rfl⟩)

inductive Leads (z : Port f) : Port f → Prop
  | stop : Leads z z
  | step {a b} : (a,some b) ∈ D.entries → Leads z b → Leads z a

theorem leads_step {z a b} (hz : z ∈ D.ends) (h : (a,some b) ∈ D.entries) :
    D.Leads z a ↔ D.Leads z b := by
  refine ⟨?_,.step h⟩
  intro ha
  cases ha with
  | stop => cases D.functional h (D.end_entry hz)
  | step h' k =>
    cases D.functional h h'
    exact k

/-- Pulling back the set of ports leading to a particular terminal
along the sewing quotient is well-defined. -/
def basin (z : Port f) (hz : z ∈ D.ends) : D.Arrow → Prop :=
  Quot.lift (D.Leads z) (by
    intro a b hab
    cases hab with
    | parallel h => exact propext (D.leads_step hz (front_entry h))
    | opposite h => exact propext (D.leads_step hz (rear_entry h)).symm)

theorem end_injective {a b} (ha : a ∈ D.ends) (hb : b ∈ D.ends)
    (he : D.arrow a = D.arrow b) : a = b := by
  have hh : D.basin a ha (D.arrow a) := Leads.stop
  rw [he] at hh
  change D.Leads a b at hh
  cases hh with
  | stop => rfl
  | step h _ => cases D.functional h (D.end_entry hb)

theorem ends_sublist : D.ends.Sublist D.ports := by
  have hh (l : List (MarkedFace f x)) :
      (l.flatMap MarkedFace.rim).Sublist (l.flatMap MarkedFace.contour) := by
    induction l with
    | nil => exact .refl _
    | cons a l ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      exact ((List.sublist_append_right a.front a.rim).trans
        (List.sublist_append_left _ (turn a.rear))).append ih
  exact (hh D.faces).append (.refl _)

/-- These occurrences are the triangular edge positions in contour
order followed by the exterior positions in reverse orientation. -/
def sides := D.outline D.ends

theorem sides_nodup : D.sides.Nodup :=
  (D.sewn.distinct.sublist D.ends_sublist).map_on (fun _ ha _ hb => D.end_injective ha hb)

end Pattern
end Sewing
end IU1077.Cap.Development.Incidence
