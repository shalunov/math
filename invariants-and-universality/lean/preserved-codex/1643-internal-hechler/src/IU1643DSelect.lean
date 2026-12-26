import IU1643Proper

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

abbrev Fn (D : Book) (X Y : Type) := {f : X → P → Y → Prop // Total D f}
variable {D : Book} {X Y : Type}

def Above (D : Book) (r : X → P → Y → Prop) (x : X) (p : P) (y : Y) :=
  ∃ q, Ext D ⊤ p q ∧ r x q y

def Resolved (D : Book) (r : X → P → Y → Prop) (x : X) (p : P) (y : Y) :=
  Above D r x p y ∨ ∀ q, Ext D ⊤ q p → ∀ z, ¬ Above D r x q z

/-- Refine to the least possible output in a well-order. Once that
output has a witness above the current condition it is stable. -/
theorem resolution (D : Book) (r : X → P → Y → Prop) (base : Y) :
    ∃ f : Fn D X Y, ∀ x p y, f.val x p y → Resolved D r x p y := by
  let poss (x : X) (p : P) : Set Y := {y | ∃ q, Ext D ⊤ q p ∧ Above D r x q y}
  let f (x : X) (p : P) (y : Y) := (Above D r x p y ∧
      ∀ z ∈ poss x p, ¬WellOrderingRel z y) ∨ (y = base ∧ ¬(poss x p).Nonempty)
  have back (x : X) {p q : P} (h : Ext D ⊤ q p) : poss x q ⊆ poss x p := by
    rintro y ⟨s,a,b⟩
    exact ⟨s,trans a h,b⟩
  have tot : Total D f := by
    refine ⟨?_,?_,?_⟩
    · intro p x
      by_cases h : (poss x p).Nonempty
      · have wf : WellFounded (WellOrderingRel (α := Y)) := WellOrderingRel.isWellOrder.wf
        obtain ⟨q,hq,v⟩ := wf.min_mem _ h
        exact ⟨q,_,hq,Or.inl ⟨v,fun z hz => wf.not_lt_min _ (back x hq hz)⟩⟩
      · exact ⟨p,base,refl ..,Or.inr ⟨rfl,h⟩⟩
    · intro x p y z u v
      rcases u with ⟨a,b⟩|⟨a,b⟩ <;> rcases v with ⟨c,d⟩|⟨c,d⟩
      · rcases trichotomous_of WellOrderingRel y z with l|e|t
        · exact False.elim (d _ ⟨p,refl ..,a⟩ l)
        · exact e
        · exact False.elim (b _ ⟨p,refl ..,c⟩ t)
      · exact False.elim (d ⟨y,p,refl ..,a⟩)
      · exact False.elim (b ⟨z,p,refl ..,c⟩)
      · exact a.trans c.symm
    · intro x p q y u h
      rcases u with ⟨⟨s,a,b⟩,c⟩|⟨a,b⟩
      · exact Or.inl ⟨⟨s,trans h a,b⟩,fun z hz => c z (back x h hz)⟩
      · exact Or.inr ⟨a,fun w => b (w.mono (back x h))⟩
  refine ⟨⟨f,tot⟩,?_⟩
  rintro x p y (⟨h,_⟩|⟨_,no⟩)
  · exact Or.inl h
  · exact Or.inr fun q hq z w => no ⟨z,q,hq,w⟩

def resolve (D : Book) (r : X → P → Y → Prop) (base : Y) : Fn D X Y :=
  (resolution D r base).choose

theorem resolved {r : X → P → Y → Prop} {base : Y} {x : X} {p : P} {y : Y}
    (h : (resolve D r base).val x p y) : Resolved D r x p y :=
  (resolution D r base).choose_spec x p y h

end
end InvariantsUniversality.FixedMoving.Decoder
