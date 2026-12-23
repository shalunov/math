module
public import JointGroupsTrimExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem cofinalAt_finite_single {A B : Type u} {R : A → B → Prop} (q : Cardinal.{u})
    (hq : q < ℵ₀) (e : B)
    (join : B → B → B)
    (left : ∀ a x y, R a x → R a (join x y))
    (right : ∀ a x y, R a y → R a (join x y)) :
    CofinalAt R q → CofinalAt R 1 := by
  rintro ⟨S,hS,hcov⟩
  have hfin : S.Finite := by
    have hh := hS.trans_lt hq
    rw [Cardinal.lt_aleph0_iff_finite] at hh
    exact Set.toFinite _
  have merge : ∃ b : B, ∀ a, (∃ x ∈ S, R a x) → R a b := by
    clear hS hcov
    induction S,hfin using Set.Finite.induction_on with
    | empty => exact ⟨e,by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨join y b,?_⟩
      rintro a ⟨x,hx,hax⟩
      rcases Set.mem_insert_iff.mp hx with h | h
      · exact left a y b (h ▸ hax)
      · exact right a y b (hb a ⟨x,h,hax⟩)
  obtain ⟨b,hb⟩ := merge
  exact ⟨{b},(Cardinal.mk_singleton b).le,fun a => ⟨b,rfl,hb a (hcov a)⟩⟩

theorem bounded_union_card {X : Type u} {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (S T : SmallSubset X b) : Cardinal.mk (S.val ∪ T.val : Set X) ≤ b :=
  (Cardinal.mk_union_le _ _).trans ((add_le_add S.property T.property).trans_eq (Cardinal.add_eq_self hb))

theorem setCover_finite_single {I : Type u} (J : ExceptionIdeal I) (X : I → Type u)
    {a b : I → Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i) {q : Cardinal.{u}} (hq : q < ℵ₀) :
    SetCover J X a b q → SetCover J X a b 1 := by
  apply cofinalAt_finite_single q hq (fun i => ⟨∅,by simp⟩)
    (fun S T i => ⟨(S i).val ∪ (T i).val, bounded_union_card (hb i) (S i) (T i)⟩)
  · intro A S T h
    exact outside_mono J (fun i hi x hx => Or.inl (hi hx)) h
  · intro A S T h
    exact outside_mono J (fun i hi x hx => Or.inr (hi hx)) h

def tableFrom {X : Type u} {b : Cardinal.{u}} {R C : Type u}
    (fr : R ↪ b.ord.ToType) (fc : C ↪ b.ord.ToType) (F : R → C → X) : TableCode X b :=
  ⟨Set.range fr,Set.range fc,fun r c => F ((Equiv.ofInjective fr fr.injective).symm r) ((Equiv.ofInjective fc fc.injective).symm c)⟩

section MergeTables
variable {X : Type u} [Inhabited X] {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (A B : TableCode X b)

def sumEmbedding {P Q : Set b.ord.ToType} : (P ⊕ Q) ↪ b.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp (by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
    exact (add_le_add ((Cardinal.mk_subtype_le P).trans_eq (Cardinal.mk_ord_toType _))
      ((Cardinal.mk_subtype_le Q).trans_eq (Cardinal.mk_ord_toType _))).trans_eq (Cardinal.add_eq_self hb)))

def sumTable : TableCode X b :=
  tableFrom (sumEmbedding hb) (sumEmbedding hb)
    (fun r c => match r,c with
      | .inl r, .inl c => A.val r c
      | .inr r, .inr c => B.val r c
      | _,_ => default)

theorem sumTable_left : TableReceives A (sumTable hb A B) := by
  let er := Equiv.ofInjective (sumEmbedding (P:=A.rows) (Q:=B.rows) hb) (sumEmbedding hb).injective
  let ec := Equiv.ofInjective (sumEmbedding (P:=A.cols) (Q:=B.cols) hb) (sumEmbedding hb).injective
  refine ⟨⟨fun x => er (.inl x),er.injective.comp Sum.inl_injective⟩,
    ⟨fun x => ec (.inl x),ec.injective.comp Sum.inl_injective⟩,?_⟩
  intro r c
  change (match er.symm (er (.inl r)), ec.symm (ec (.inl c)) with
    | .inl x, .inl y => A.val x y
    | .inr x, .inr y => B.val x y
    | _,_ => default) = _
  simp

theorem sumTable_right : TableReceives B (sumTable hb A B) := by
  let er := Equiv.ofInjective (sumEmbedding (P:=A.rows) (Q:=B.rows) hb) (sumEmbedding hb).injective
  let ec := Equiv.ofInjective (sumEmbedding (P:=A.cols) (Q:=B.cols) hb) (sumEmbedding hb).injective
  refine ⟨⟨fun x => er (.inr x),er.injective.comp Sum.inr_injective⟩,
    ⟨fun x => ec (.inr x),ec.injective.comp Sum.inr_injective⟩,?_⟩
  intro r c
  change (match er.symm (er (.inr r)), ec.symm (ec (.inr c)) with
    | .inl x, .inl y => A.val x y
    | .inr x, .inr y => B.val x y
    | _,_ => default) = _
  simp

end MergeTables

theorem TableReceives.trans {X : Type u} {a b c : Cardinal.{u}}
    {A : TableCode X a} {B : TableCode X b} {C : TableCode X c}
    (h₁ : TableReceives A B) (h₂ : TableReceives B C) : TableReceives A C := by
  obtain ⟨f₁,g₁,h₁⟩ := h₁
  obtain ⟨f₂,g₂,h₂⟩ := h₂
  exact ⟨f₁.trans f₂,g₁.trans g₂,fun r c => (h₂ _ _).trans (h₁ r c)⟩

theorem tableCover_finite_single {I : Type u} (J : ExceptionIdeal I) (X : I → Type u)
    [∀ i, Inhabited (X i)] {a b : I → Cardinal.{u}} (hb : ∀ i, ℵ₀ ≤ b i)
    {q : Cardinal.{u}} (hq : q < ℵ₀) : TableCover J X a b q → TableCover J X a b 1 := by
  apply cofinalAt_finite_single q hq (fun _ => ⟨∅,∅,fun x _ => False.elim x.property⟩)
    (fun S T i => sumTable (hb i) (S i) (T i))
  · intro A S T h
    exact outside_mono J (fun i hi => hi.trans (sumTable_left (hb i) (S i) (T i))) h
  · intro A S T h
    exact outside_mono J (fun i hi => hi.trans (sumTable_right (hb i) (S i) (T i))) h

#print axioms setCover_finite_single
#print axioms tableCover_finite_single
end
end IU.Root.Ch17.JointGroups
