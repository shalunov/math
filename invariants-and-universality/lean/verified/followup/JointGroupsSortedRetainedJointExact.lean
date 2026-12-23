module
public import JointGroupsSortedRetainedImageExact
public import JointGroupsUpperBudgetExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem joint_retained_cover {I : Type u} (J : ExceptionIdeal I)
    {A B C X : I → Type u} {a b : I → Cardinal.{u}}
    {R : ∀ i, A i → B i → Prop} {S : ∀ i, A i → C i → Prop}
    (image : ∀ i, A i → B i → SmallSubset (X i) (a i))
    (retain : ∀ i, B i → SmallSubset (X i) (b i) → C i)
    (hRet : ∀ i x y U, R i x y → (image i x y).val ⊆ U.val → S i x (retain i y U))
    {p q : Cardinal.{u}} (hR : JointCover J R p) (hC : SetCover J X a b q) :
    JointCover J S (p*q) := by
  obtain ⟨A₀,hA,hR⟩ := hR
  obtain ⟨B₀,hB,hC⟩ := hC
  let F (t : A₀ × B₀) (i : I) := retain i (t.1.val i) (t.2.val i)
  refine ⟨Set.range F,Cardinal.mk_range_le.trans ?_,fun x => ?_⟩
  · rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_le_mul' hA hB
  · obtain ⟨y,hy,hxy⟩ := hR x
    obtain ⟨U,hU,hCov⟩ := hC (fun i => image i (x i) (y i))
    refine ⟨F (⟨y,hy⟩,⟨U,hU⟩),⟨_,rfl⟩,?_⟩
    exact J.downward (t:={i | ¬R i (x i) (y i)} ∪ {i | ¬ (image i (x i) (y i)).val ⊆ (U i).val})
      (fun i hi => by
        by_cases h : R i (x i) (y i)
        · exact Or.inr (fun hz => hi (hRet i (x i) (y i) (U i) h hz))
        · exact Or.inl h)
      (J.union_mem hxy hCov)

def JointSortedSetCover {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i => SortedSetReceives (S:=P i) (a:=a i) (b:=b i)) q

def JointSortedPureCover {I : Type u} (J : ExceptionIdeal I) (P : I → SortedOperationSignature.{u})
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i => SortedPureReceives (S:=P i) (a:=a i) (b:=b i)) q

theorem joint_sorted_pure_retained_cover {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) [∀ i, Countable (P i).sorts] [∀ i, Countable (P i).Sym]
    {a b c : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hc : ∀ i, ℵ₀ ≤ c i)
    {p q : Cardinal.{u}}
    (hR : JointSortedPureCover J P a c p) (hS : SetCover J (fun i => (c i).ord.ToType) a b q) :
    JointSortedPureCover J P a b (p*q) :=
  joint_retained_cover J (fun i => sortedRequestImage (ha i) (hc i))
    (fun i H U => sortedRetainedGroupHost (hc i) H U (hb i))
    (fun i A H U h hU => sortedRetainedGroupHost_receives (ha i) (hc i) A H (hb i) U h hU) hR hS

def enlargeSortedSetHost {P : SortedOperationSignature.{u}} {b c : Cardinal.{u}} (hbc : b ≤ c)
    (H : SortedSetCode P b) : SortedSetCode P c :=
  normalizedSortedSet (fun s => H.carrier s) (fun s => ⟨⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩⟩)
    (fun _ => ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)).trans hbc) H.operate

theorem enlargeSortedSetHost_receives {P : SortedOperationSignature.{u}} {a b c : Cardinal.{u}}
    (hbc : b ≤ c) (A : SortedSetCode P a) (H : SortedSetCode P b)
    (h : SortedSetReceives A H) : SortedSetReceives A (enlargeSortedSetHost hbc H) := by
  obtain ⟨e,h⟩ := h
  exact into_normalizedSortedSet A _ _ _ H.operate e h

#print axioms joint_sorted_pure_retained_cover
end
end IU.Root.Ch17.JointGroups
