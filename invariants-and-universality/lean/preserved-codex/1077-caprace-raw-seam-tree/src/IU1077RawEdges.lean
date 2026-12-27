import IU1077RawSeams
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- The edge bijection remembers the actual seam names. -/
def oldEdge (p q : List (Port f)) (a : Port f) (e : Edge (p ++ q)) :
    Edge (p ++ a :: mate a :: q) :=
  ⟨e.val,(supported _).mp ((keys_iff p q a e.val).mpr (.inl ((supported _).mpr e.property)))⟩

def newEdge (p q : List (Port f)) (a : Port f) : Edge (p ++ a :: mate a :: q) :=
  ⟨a.key,_,_,first p q a,rfl⟩

def graft (p q : List (Port f)) (a : Port f) :
    Option (Edge (p ++ q)) → Edge (p ++ a :: mate a :: q)
  | none => newEdge p q a
  | some e => oldEdge p q a e

theorem key_lt (hf : Fresh p q a) (e : Edge (p ++ q)) : e.val < a.key := by
  obtain ⟨_,_,s,he⟩ := e.property
  rw [he]
  exact hf _ s.mem

theorem graft_bijective (hf : Fresh p q a) : Function.Bijective (graft p q a) := by
  constructor
  · intro u v h
    have eq := congrArg Subtype.val h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some e => exact ((key_lt hf e).ne eq.symm).elim
    | some e =>
      cases v with
      | none => exact ((key_lt hf e).ne eq).elim
      | some d => exact congrArg some (Subtype.ext eq)
  intro e
  rcases (keys_iff p q a e.val).mp ((supported _).mpr e.property) with hold|he
  · exact ⟨some ⟨e.val,(supported _).mp hold⟩,Subtype.ext rfl⟩
  exact ⟨none,Subtype.ext he.symm⟩

noncomputable def graftEquiv (hf : Fresh p q a) :
    Option (Edge (p ++ q)) ≃ Edge (p ++ a :: mate a :: q) :=
  Equiv.ofBijective (graft p q a) (graft_bijective hf)

theorem graft_key (hf : Fresh p q a) (e : Edge (p ++ q)) :
    (graftEquiv hf (some e)).val = e.val ∧ (graftEquiv hf none).val = a.key := ⟨rfl,rfl⟩

/-- In the new coordinates a retained edge has exactly its old incidences. -/
theorem old_readback (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (e : Edge (p ++ q)) (x y : Vertex (p ++ a :: mate a :: q)) :
    Link (p ++ a :: mate a :: q) (graftEquiv hf (some e)).val x y ↔
      ∃ u v, Link (p ++ q) e.val u v ∧ prune h hf x = some u ∧ prune h hf y = some v := by
  change Link _ e.val x y ↔ _
  constructor
  · intro d
    rcases (links _ _).mp d with ⟨u,v,s,rfl,rfl⟩|⟨he,_⟩
    · exact ⟨u,v,s,remove_insert h hf u,remove_insert h hf v⟩
    exact ((key_lt hf e).ne he).elim
  rintro ⟨u,v,s,hx,hy⟩
  have ex : x = insert p q a u := (prune h hf).injective (hx.trans (remove_insert h hf u).symm)
  have ey : y = insert p q a v := (prune h hf).injective (hy.trans (remove_insert h hf v).symm)
  rw [ex,ey]
  exact link_insert a s

/-- The new edge has exactly two directed incidences, interchanged by reversal. -/
theorem new_readback (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (x y : Vertex (p ++ a :: mate a :: q)) :
    Link (p ++ a :: mate a :: q) (graftEquiv hf none).val x y ↔
      (prune h hf x = some (base p q) ∧ prune h hf y = none) ∨
      (prune h hf x = none ∧ prune h hf y = some (base p q)) := by
  change Link _ a.key x y ↔ _
  have some_iff (z) : prune h hf z = some (base p q) ↔ z = insert p q a (base p q) :=
    ⟨fun he => (prune h hf).injective (he.trans (remove_insert h hf (base p q)).symm),
      fun he => (congrArg (prune h hf) he).trans (remove_insert h hf (base p q))⟩
  have none_iff (z) : prune h hf z = none ↔ z = leaf p q a :=
    ⟨fun he => (prune h hf).injective (he.trans (remove_leaf h hf).symm),
      fun he => (congrArg (prune h hf) he).trans (remove_leaf h hf)⟩
  rw [some_iff,none_iff,none_iff,some_iff,links]
  constructor
  · rintro (⟨u,v,d,_⟩|⟨_,hs⟩)
    · exact (fresh_absent hf u v d).elim
    exact hs
  exact fun hs => .inr ⟨rfl,hs⟩

theorem no_edges (e : Edge ([] : List (Port f))) : False := by
  obtain ⟨_,_,s,_⟩ := e.property
  exact Nat.not_lt_zero _ s.lt

theorem two_occurrences (h : Stitched f L) (e : Edge L) :
    ∃ u v : Fin L.length, u ≠ v ∧ L[v] = mate L[u] ∧
      ∀ w, seam L w = e ↔ w = u ∨ w = v := by
  obtain ⟨u,rfl⟩ := seam_surjective L e
  obtain ⟨j,s,uniq⟩ := opposite_exists h (List.getElem?_eq_getElem u.isLt)
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp s
  let v : Fin L.length := ⟨j,hj⟩
  have hv : L[v] = mate L[u] := he
  refine ⟨u,v,fun eq => mate_ne L[u] (hv.symm.trans (congrArg (fun i : Fin L.length => L[i]) eq.symm)),hv,?_⟩
  intro w
  rw [eq_comm,seam_eq h]
  constructor
  · rintro (hw|hw)
    · exact .inl hw.symm
    exact .inr (Fin.ext (uniq _ (List.getElem?_eq_some_iff.mpr ⟨w.isLt,hw⟩)))
  rintro (rfl|rfl)
  · exact .inl rfl
  exact .inr hv

end Raw
end IU1077.Cap.Development.Incidence.Sewing
