import JR.Core

/-! Normal forms for directed paths. -/
open Set Relation
namespace JR

variable {X Y : Type*} {R M : Set (X × Y)}

/-- A path starting with a forward edge. Each additional step traverses
one good edge backwards and another forward edge. -/
inductive Route (R M : Set (X × Y)) (a : X) : Y → Prop where
  | start {y} (h : (a,y) ∈ R) : Route R M a y
  | step {y x z} (h : Route R M a y) (g : (x,y) ∈ M ∩ R) (f : (x,z) ∈ R) :
      Route R M a z

theorem Route.to_path {a : X} {d : Y} (h : Route R M a d) {Z : Type*} (p : X → Z) (q : Y → Z) :
    ReflTransGen (Edge R M p q) (p a) (q d) := by
  induction h with
  | start h => exact .single (.inl ⟨_, _, h, rfl, rfl⟩)
  | @step y x z _ g f ih =>
    exact (ih.tail (c := p x) (.inr ⟨x, y, g, rfl, rfl⟩)).tail (.inl ⟨x, z, f, rfl, rfl⟩)

private def State (R M : Set (X × Y)) (a : X) : X ⊕ Y → Prop
  | .inl x => x = a ∨ ∃ y, Route R M a y ∧ (x,y) ∈ M ∩ R
  | .inr y => Route R M a y

private theorem state_step {a : X} {u v : X ⊕ Y} (hu : State R M a u)
    (h : Edge R M Sum.inl Sum.inr u v) : State R M a v := by
  rcases h with ⟨x,y,f,rfl,rfl⟩ | ⟨x,y,g,rfl,rfl⟩
  · change x = a ∨ ∃ z, Route R M a z ∧ (x,z) ∈ M ∩ R at hu
    rcases hu with rfl | ⟨z, hz, g⟩
    · exact Route.start f
    · exact hz.step g f
  · exact Or.inr ⟨y, hu, g⟩

theorem bipartite_normal {a : X} {d : Y}
    (h : ReflTransGen (Edge R M Sum.inl Sum.inr) (.inl a) (.inr d)) : Route R M a d := by
  have aux : ∀ v, ReflTransGen (Edge R M Sum.inl Sum.inr) (.inl a) v → State R M a v := by
    intro v hv
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ e ih => exact state_step ih e
  exact aux _ h

/-- A finite sequence of forward pairs. A reversed good pair occurs at
every gap between two successive forward pairs. -/
theorem Route.tuple {a : X} {d : Y} (h : Route R M a d) :
    ∃ (n : ℕ) (x : Fin (n+1) → X) (y : Fin (n+1) → Y),
      x 0 = a ∧ y (Fin.last n) = d ∧ (∀ i, (x i, y i) ∈ R) ∧
      ∀ i : Fin n, (x i.succ, y i.castSucc) ∈ M ∩ R := by
  induction h with
  | @start y f =>
    exact ⟨0, fun _ => a, fun _ => y, rfl, rfl, fun _ => f, fun i => Fin.elim0 i⟩
  | @step y u v _ g f ih =>
    obtain ⟨n, x, z, hx, hz, hr, hg⟩ := ih
    refine ⟨n+1, Fin.snoc x u, Fin.snoc z v, ?_, ?_, ?_, ?_⟩
    · rw [Fin.snoc_apply_zero, hx]
    · rw [Fin.snoc_last]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact f
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hr j
    · intro i
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, hz]
        exact g
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hg j

section Preorder

variable {S N : Set (X × X)}

/-- Compress a consecutive pair of forward arrows. -/
theorem Route.forward {a y z : X} (h : Route S N a y)
    (ht : ∀ ⦃u v w⦄, (u,v) ∈ S → (v,w) ∈ S → (u,w) ∈ S)
    (f : (y,z) ∈ S) : Route S N a z := by
  cases h with
  | start h => exact .start (ht h f)
  | step h g k => exact h.step g (ht k f)

/-- Length zero and consecutive reverse arrows are handled by diagonal
forward arrows. No coordinates need to be distinct. -/
theorem preorder_normal (hr : ∀ x, (x,x) ∈ S)
    (ht : ∀ ⦃u v w⦄, (u,v) ∈ S → (v,w) ∈ S → (u,w) ∈ S)
    {a d : X} (h : ReflTransGen (Edge S N id id) a d) : Route S N a d := by
  induction h with
  | refl => exact .start (hr a)
  | tail _ e ih =>
    rcases e with ⟨x,y,f,rfl,rfl⟩ | ⟨x,y,g,rfl,rfl⟩
    · exact ih.forward ht f
    · exact ih.step g (hr x)

end Preorder
end JR
