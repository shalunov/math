import IU1077RawSeams
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- Multigraph walks record seam keys in order. The two orientations of a
seam have the same key, and parallel seams would have distinct keys. -/
inductive Route (L : List (Port f)) : Vertex L → List ℕ → Vertex L → Prop
  | nil (x) : Route L x [] x
  | step {x y z e es} : Link L e x y → Route L y es z → Route L x (e :: es) z

variable {x y z : Vertex L} {es ds : List ℕ}

theorem Route.append (r : Route L x es y) (s : Route L y ds z) : Route L x (es ++ ds) z := by
  induction r with
  | nil => exact s
  | step e _ ih => exact .step e (ih s)

theorem Route.reverse (h : Stitched f L) (r : Route L x es y) :
    Route L y es.reverse x := by
  induction r with
  | nil => exact .nil _
  | step e _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.step (reverse_link h e) (.nil _))

theorem Route.inserted (a : Port f) {u v : Vertex (p ++ q)} (r : Route (p ++ q) u es v) :
    Route (p ++ a :: mate a :: q) (insert p q a u) es (insert p q a v) := by
  induction r with
  | nil => exact .nil _
  | step e _ ih => exact .step (link_insert a e) ih

def Connected (L : List (Port f)) := ∀ x y, ∃ es, Route L x es y

/-- No nonempty closed trail, including a single loop or a two-edge
cycle. The test is on actual seam names, not just endpoint pairs. -/
def Acyclic (L : List (Port f)) :=
  ∀ x es, Route L x es x → es.Nodup → es = []

theorem connected_step (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (hc : Connected (p ++ q)) : Connected (p ++ a :: mate a :: q) := by
  intro u v
  let B := insert p q a (base p q)
  have reach (x : Vertex (p ++ a :: mate a :: q)) :
      ∃ es, Route (p ++ a :: mate a :: q) B es x := by
    rcases leaf_or_old h hf x with rfl|⟨y,rfl⟩
    · exact ⟨_,.step (outward p q a) (.nil _)⟩
    obtain ⟨ds,s⟩ := hc (base p q) y
    exact ⟨ds,s.inserted a⟩
  obtain ⟨ds,r⟩ := reach u
  obtain ⟨es,s⟩ := reach v
  exact ⟨_,(r.reverse (.stitch p q a h hf)).append s⟩

/-- Without the new key a walk either stays at the isolated middle cut
or descends as the very same key sequence. -/
theorem avoid (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    {u v : Vertex (p ++ a :: mate a :: q)}
    (r : Route (p ++ a :: mate a :: q) u es v) (hn : a.key ∉ es) :
    (u = leaf p q a ∧ v = leaf p q a ∧ es = []) ∨
    ∃ x y, Route (p ++ q) x es y ∧ u = insert p q a x ∧ v = insert p q a y := by
  induction r with
  | nil u =>
    rcases leaf_or_old h hf u with rfl|⟨y,rfl⟩
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr ⟨y,y,.nil _,rfl,rfl⟩
  | @step u v w e ds d _ ih =>
    have ne : e ≠ a.key := fun he => hn (List.mem_cons.mpr (.inl he.symm))
    rcases (links _ _).mp d with ⟨x,y,edge,rfl,rfl⟩|⟨eq,_⟩
    · rcases ih (fun hm => hn (List.mem_cons_of_mem _ hm)) with
        ⟨eq,_⟩|⟨y',z,t,eq,ez⟩
      · exact (leaf_new h hf _ eq.symm).elim
      have hh := insert_injective h hf eq
      subst y'
      exact .inr ⟨x,z,.step edge t,rfl,ez⟩
    exact (ne eq).elim

theorem avoid_side (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    {u v : Vertex (p ++ a :: mate a :: q)}
    (r : Route (p ++ a :: mate a :: q) u es v) (hn : a.key ∉ es) :
    u = leaf p q a ↔ v = leaf p q a := by
  rcases avoid h hf r hn with ⟨rfl,rfl,_⟩|⟨x,y,_,rfl,rfl⟩
  · exact Iff.rfl
  exact iff_of_false (leaf_new h hf x).symm (leaf_new h hf y).symm

/-- A trail using the fresh seam crosses the singleton cut exactly once. -/
theorem crosses (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    {u v : Vertex (p ++ a :: mate a :: q)}
    (r : Route (p ++ a :: mate a :: q) u es v) (nd : es.Nodup) (used : a.key ∈ es) :
    u = leaf p q a ↔ v ≠ leaf p q a := by
  induction r with
  | nil => cases used
  | @step u v w e ds d t ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp used with eq|later
    · subst e
      rw [Ne,← avoid_side h hf t hne]
      rcases (links _ _).mp d with ⟨x,y,edge,_⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (fresh_absent hf x y edge).elim
      · exact iff_of_false (leaf_new h hf _).symm (fun he => he rfl)
      exact iff_of_true rfl (leaf_new h hf _).symm
    have side := avoid_side h hf (.step d (.nil v)) (by
      simp only [List.mem_singleton]
      exact fun he => hne (he ▸ later))
    exact side.trans (ih ht later)

theorem acyclic_step (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (hc : Acyclic (p ++ q)) : Acyclic (p ++ a :: mate a :: q) := by
  intro x es r nd
  have hn : a.key ∉ es := by
    intro used
    have flip := crosses h hf r nd used
    exact iff_not_self flip
  rcases avoid h hf r hn with ⟨_,_,done⟩|⟨u,v,t,eu,ev⟩
  · exact done
  have eq := insert_injective h hf (eu.symm.trans ev)
  subst v
  exact hc u es t nd

end Raw
end IU1077.Cap.Development.Incidence.Sewing
