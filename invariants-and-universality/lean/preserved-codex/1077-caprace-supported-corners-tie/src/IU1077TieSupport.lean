import IU1077TieQuotient
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Support of representatives before taking the original Tie quotient. -/
def Used : Option (Port f) → Prop
  | none => True
  | some a => a ∈ D.ports

theorem used_mate {a : Port f} (h : D.Used (some a)) : D.Used (some (mate a)) :=
  D.sewn.closed _ h

variable {D} {a b : Port f}

/-- Recover an indexed zip entry, including the face occurrence. -/
theorem Bank.indexed (e : D.Bank a b) :
    ∃ (u : D.Face) (t : D.Along u), D.frontPort u t = a ∧ D.rearPort u t = b := by
  obtain ⟨face,hf,hz⟩ := e
  obtain ⟨u,rfl⟩ := List.get_of_mem hf
  change (a,b) ∈ (D.tile u).front.zip (D.tile u).rear at hz
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
  rw [List.getElem_zip] at he
  have hi' : i < (D.tile u).front.length := by
    rw [List.length_zip] at hi
    exact (lt_min_iff.mp hi).1
  exact ⟨u,⟨i,hi'⟩,Prod.mk.inj he⟩

/-- The second endpoint lies at the occurrence of the mate of b. -/
theorem Bank.realized (e : D.Bank a b) :
    ∃ i j : D.Occ, D.bankMate i = some j ∧ D.port i = a ∧ D.port j = mate b := by
  obtain ⟨u,t,rfl,rfl⟩ := e.indexed
  exact ⟨D.frontPos u t,D.rearPos u t,(D.bank_some _ _).mpr ⟨u,t,.inl ⟨rfl,rfl⟩⟩,
    D.front_read u t,D.rear_read u t⟩

theorem Bank.used (e : D.Bank a b) : D.Used (some a) ∧ D.Used (some b) := by
  obtain ⟨i,j,_,rfl,hj⟩ := e.realized
  have hm := (D.occ_at j).mem
  rw [hj] at hm
  exact ⟨(D.occ_at i).mem,by simpa only [Used,mate_mate] using D.sewn.closed _ hm⟩

theorem Weld.used (e : D.Weld a b) : D.Used (some a) ∧ D.Used (some b) := by
  cases e with
  | parallel h => exact h.used
  | opposite h => exact ⟨D.used_mate h.used.1,D.used_mate h.used.2⟩

theorem Block.suffix_used {p q : List (Port f)} (h : D.Block (p ++ q)) :
    D.Used q.head? := by
  cases q with
  | nil => exact True.intro
  | cons a q => exact h.mem (List.mem_append_right _ (List.mem_cons_self ..))

/-- Neither endpoint of a Tie generator can be an unsupported port. -/
theorem Tie.used {u v : Option (Port f)} (e : D.Tie u v) : D.Used u ∧ D.Used v := by
  cases e with
  | seam s => exact s.used
  | @first l h =>
    have h' : D.Block ([] ++ l) := h
    exact ⟨True.intro,h'.suffix_used⟩
  | @next p a q h =>
    have h' : D.Block ((p ++ [a]) ++ q) := by rw [List.append_assoc]; exact h
    exact ⟨D.used_mate (a := a) (h.mem (List.mem_append_right _ (List.mem_cons_self ..))),
      h'.suffix_used⟩

variable (D)

/-- A marker constant along all original ties. -/
def supportedClass : D.Point → Prop :=
  Quot.lift D.Used (fun _ _ e => propext (iff_of_true e.used.1 e.used.2))

theorem point_mem_iff (u : Option (Port f)) : D.point u ∈ D.vertices ↔ D.Used u := by
  constructor
  · intro hu
    change D.supportedClass (D.point u)
    rcases hu with h|⟨e,⟨a,ha,rfl⟩,he⟩
    · rw [h]
      exact True.intro
    rw [← he]
    exact ha
  intro hu
  cases u with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨D.arrow a,⟨a,hu,rfl⟩,rfl⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
