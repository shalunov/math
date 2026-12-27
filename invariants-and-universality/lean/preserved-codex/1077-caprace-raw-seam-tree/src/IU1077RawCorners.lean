import IU1077RawNoncrossing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- There is one position before each port, or a single base position
when there are no ports. The terminal cut wraps to position zero. -/
abbrev Position (L : List (Port f)) := Fin (max 1 L.length)

def pos (L : List (Port f)) (i : ℕ) : Position L :=
  ⟨if i < L.length then i else 0, by split <;> omega⟩

theorem pos_val (u : Position L) : pos L u.val = u := by
  apply Fin.ext
  change (if u.val < L.length then u.val else 0) = u.val
  have hu := u.isLt
  split <;> omega

theorem pos_zero (L : List (Port f)) : (pos L 0).val = 0 := by simp [pos]

theorem pos_end (L : List (Port f)) : pos L L.length = pos L 0 := by
  apply Fin.ext
  simp [pos]

theorem pos_le (u : Position L) : u.val ≤ L.length := by
  have h := u.isLt
  omega

theorem cyclic_eval {X : Type} (g : ℕ → X) (hg : g L.length = g 0) (hi : i ≤ L.length) :
    g (pos L i).val = g i := by
  rcases hi.eq_or_lt with rfl|hlt
  · rw [pos_end,pos_zero,hg]
  simp only [pos,ite_eq_left hlt]

/-- Identify the initial corner of one occurrence with the terminal
corner of its opposite. Swapping the two occurrences gives the other end. -/
inductive Join (L : List (Port f)) : Position L → Position L → Prop
  | seam {i j : ℕ} {a : Port f} : At L i a → At L j (mate a) →
      Join L (pos L i) (pos L (j+1))

abbrev Vertex (L : List (Port f)) := Quot (Join L)
def corner (L : List (Port f)) (i : ℕ) : Vertex L := Quot.mk _ (pos L i)

theorem wrap (L : List (Port f)) : corner L L.length = corner L 0 := by
  rw [corner,pos_end]; rfl

theorem joined (u : At L i a) (v : At L j (mate a)) :
    corner L i = corner L (j+1) := Quot.sound (.seam u v)

theorem joined_rev (u : At L i a) (v : At L j (mate a)) :
    corner L (i+1) = corner L j :=
  (joined v (by rw [mate_mate]; exact u : At L i (mate (mate a)))).symm

theorem represent (x : Vertex L) : ∃ i ≤ L.length, x = corner L i := by
  induction x using Quot.inductionOn with
  | _ u => exact ⟨u.val,pos_le u,congrArg (Quot.mk (Join L)) (pos_val u).symm⟩

theorem finite_vertices (L : List (Port f)) : Finite (Vertex L) :=
  Finite.of_surjective (Quot.mk (Join L)) (by
    intro x
    induction x using Quot.inductionOn with | _ u => exact ⟨u,rfl⟩)

theorem empty_root (x : Vertex ([] : List (Port f))) : x = corner [] 0 := by
  obtain ⟨i,hi,rfl⟩ := represent x
  rw [Nat.eq_zero_of_le_zero hi]

structure Compatible (L : List (Port f)) {X : Type} (g : ℕ → X) : Prop where
  cyclic : g L.length = g 0
  opposite : ∀ {i j a}, At L i a → At L j (mate a) → g i = g (j+1)

variable {X : Type} {g : ℕ → X}

def descend (hg : Compatible L g) : Vertex L → X :=
  Quot.lift (fun u => g u.val) (by
    intro u v h
    cases h with
    | seam s t =>
      exact (cyclic_eval g hg.cyclic s.lt.le).trans
        ((hg.opposite s t).trans (cyclic_eval g hg.cyclic t.lt).symm))

theorem descend_corner (hg : Compatible L g) (hi : i ≤ L.length) :
    descend hg (corner L i) = g i := cyclic_eval g hg.cyclic hi

/-- A seam is indexed by its key in this list. The original carrier of
labels is deliberately absent from edge equality. -/
def Edge (L : List (Port f)) := {k : ℕ // ∃ i a, At L i a ∧ k = a.key}

def Link (L : List (Port f)) (k : ℕ) (x y : Vertex L) : Prop :=
  ∃ i a, At L i a ∧ k = a.key ∧ x = corner L i ∧ y = corner L (i+1)

theorem supported (k : ℕ) :
    (∃ x y, Link L k x y) ↔ ∃ i a, At L i a ∧ k = a.key := by
  constructor
  · rintro ⟨_,_,i,a,h,e,_⟩
    exact ⟨i,a,h,e⟩
  rintro ⟨i,a,h,e⟩
  exact ⟨_,_,i,a,h,e,rfl,rfl⟩

def seam (L : List (Port f)) (i : Fin L.length) : Edge L :=
  ⟨L[i].key,i.val,L[i],List.getElem?_eq_getElem i.isLt,rfl⟩

theorem seam_surjective (L : List (Port f)) : Function.Surjective (seam L) := by
  rintro ⟨k,i,a,s,rfl⟩
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp s
  exact ⟨⟨i,hi⟩,Subtype.ext (congrArg Port.key e)⟩

theorem finite_edges (L : List (Port f)) : Finite (Edge L) :=
  Finite.of_surjective _ (seam_surjective L)

theorem seam_eq (h : Stitched f L) (u v : Fin L.length) :
    seam L u = seam L v ↔ u = v ∨ L[v] = mate L[u] := by
  constructor
  · intro e
    rcases h.by_key _ (List.getElem_mem u.isLt) _ (List.getElem_mem v.isLt)
        (congrArg Subtype.val e) with eq|eq
    · exact .inl (Fin.ext (h.distinct.getElem_inj_iff.mp eq.symm))
    exact .inr eq
  rintro (rfl|e)
  · rfl
  apply Subtype.ext
  change L[u].key = L[v].key
  rw [e]; rfl

theorem opposite_exists (h : Stitched f L) (s : At L i a) :
    ∃! j, At L j (mate a) := by
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (h.closed a s.mem)
  have t : At L j (mate a) := List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩
  exact ⟨j,t,fun _ u => At.unique h.distinct u t⟩

theorem reverse_link (h : Stitched f L) {x y : Vertex L} (e : Link L k x y) :
    Link L k y x := by
  obtain ⟨i,a,s,rfl,rfl,rfl⟩ := e
  obtain ⟨j,t,_⟩ := opposite_exists h s
  exact ⟨j,mate a,t,rfl,joined_rev s t,joined s t⟩

theorem same_seam (h : Stitched f L) {x y z w : Vertex L}
    (e : Link L k x y) (d : Link L k z w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  obtain ⟨i,a,s,rfl,rfl,rfl⟩ := e
  obtain ⟨j,b,t,eq,rfl,rfl⟩ := d
  rcases h.by_key _ s.mem _ t.mem eq with rfl|rfl
  · rw [At.unique h.distinct s t]
    exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨joined s t,joined_rev s t⟩

end Raw
end IU1077.Cap.Development.Incidence.Sewing
