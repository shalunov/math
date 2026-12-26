import IU844Language

/-! First-order syntax witnesses for the ZF separation and replacement schemes. -/

namespace IU844
universe u
variable {M : Type u} [L.Structure M] {α : Type}

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

def TermD (t : (α → M) → M) : Prop :=
  ∃ T : L[[(Set.univ : Set M)]].Term α, ∀ v, T.realize v = t v

def PredD (P : (α → M) → Prop) : Prop :=
  (Set.univ : Set M).Definable L {v | P v}

namespace FO
theorem proj (i : α) : TermD (fun v : α → M => v i) :=
  ⟨Term.var i, fun _ => rfl⟩

theorem const (a : M) : TermD (fun _ : α → M => a) :=
  ⟨(L.con (⟨a, Set.mem_univ _⟩ : (Set.univ : Set M))).term, fun _ => rfl⟩

variable {s t : (α → M) → M} {P Q : (α → M) → Prop}

theorem eq (a : TermD s) (b : TermD t) : PredD (fun v => s v = t v) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨x.equal y, Set.ext fun v => ?_⟩
  change (s v = t v) ↔ _
  rw [Set.mem_ofPred_eq, Formula.realize_equal, hx, hy]

theorem mem (a : TermD s) (b : TermD t) : PredD (fun v => s v ∈ᵐ t v) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  let R : L.Relations 2 := ⟨rfl⟩
  let k := L.lhomWithConstants (Set.univ : Set M)
  refine ⟨(k.onRelation R).formula ![x,y], Set.ext fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.realize_rel, LHom.map_onRelation]
  have he : (fun i => Term.realize v (![x,y] i)) = ![s v,t v] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx v
    · rw [Subsingleton.elim j 0]
      exact hy v
  rw [he]
  rfl

theorem conj (p : PredD P) (q : PredD Q) : PredD (fun v => P v ∧ Q v) :=
  Set.Definable.inter p q

theorem disj (p : PredD P) (q : PredD Q) : PredD (fun v => P v ∨ Q v) :=
  Set.Definable.union p q

theorem neg (p : PredD P) : PredD (fun v => ¬ P v) :=
  Set.Definable.compl p

theorem imp (p : PredD P) (q : PredD Q) : PredD (fun v => P v → Q v) := by
  simpa only [imp_iff_not_or] using disj (neg p) q

theorem iff (p : PredD P) (q : PredD Q) : PredD (fun v => P v ↔ Q v) := by
  simpa only [iff_iff_implies_and_implies] using conj (imp p q) (imp q p)

def drop {β : Type} (v : α ⊕ β → M) : α → M := fun i => v (.inl i)

theorem ex {F : (α → M) → M → Prop}
    (p : PredD (fun v : α ⊕ Unit → M => F (drop v) (v (.inr ())))) :
    PredD (fun v => ∃ x, F v x) := by
  have h := Set.Definable.exists_of_finite p
  unfold PredD
  refine (congrArg ((Set.univ : Set M).Definable L) (Set.ext fun v => ?_)).mp h
  change (∃ u : Unit → M, F v (u ())) ↔ _
  exact ⟨fun ⟨u,a⟩ => ⟨u (),a⟩, fun ⟨x,a⟩ => ⟨fun _ => x,a⟩⟩

theorem all {F : (α → M) → M → Prop}
    (p : PredD (fun v : α ⊕ Unit → M => F (drop v) (v (.inr ())))) :
    PredD (fun v => ∀ x, F v x) := by
  classical
  simpa only [not_exists, not_not] using neg (ex (F := fun v x => ¬ F v x) (neg p))

theorem lift (h : TermD s) :
    TermD (fun v : α ⊕ Unit → M => s (drop v)) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u.relabel Sum.inl, fun v => ?_⟩
  rw [Term.realize_relabel]
  exact hu (drop v)

end FO
end IU844
