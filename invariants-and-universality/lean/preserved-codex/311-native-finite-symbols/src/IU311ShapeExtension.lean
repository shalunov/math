import IU311OrdinalReadout

open Set Function
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311OrdinalReadout
open scoped Classical IU311FiniteSymbols

namespace IU311ShapeExtension

theorem point_belongs_to_shape {n : ℕ} (s : Fin n → Xh) (r : Cantor) :
    pointColumn (fun i => (s i).val) r ∈ shape s := by
  refine mem_insert_of_mem _ ⟨{r},?_⟩
  ext i
  simp [pointColumn,meetColumn]

theorem shape_inter {n : ℕ} (s : Fin n → Xh) {A B : Set (Fin n)}
    (a : A ∈ shape s) (b : B ∈ shape s) : A ∩ B ∈ shape s := by
  rcases mem_insert_iff.mp a with rfl|⟨F,rfl⟩
  · rw [empty_inter]
    exact mem_insert ∅ _
  · rcases mem_insert_iff.mp b with rfl|⟨G,rfl⟩
    · rw [inter_empty]
      exact mem_insert ∅ _
    · exact mem_insert_of_mem _ ⟨F ∪ G,meetColumn_union _ _ _⟩

theorem shape_mono_points {n : ℕ} {s t : Fin n → Xh}
    (h : ∀ r, pointColumn (fun i => (s i).val) r ∈ shape t) :
    shape s ⊆ shape t := by
  intro A ha
  rcases mem_insert_iff.mp ha with rfl|⟨F,rfl⟩
  · exact mem_insert ∅ _
  · induction F using Finset.induction_on with
    | empty =>
      refine mem_insert_of_mem _ ⟨∅,?_⟩
      ext i
      simp [meetColumn]
    | @insert x F hx ih =>
      rw [meetColumn_insert]
      exact shape_inter t (h x) (ih (mem_insert_of_mem _ (mem_range_self F)))

theorem shape_preserves_injective {n : ℕ} {s t : Fin n → Xh}
    (h : shape s ⊆ shape t) (iS : Injective s) : Injective t := by
  intro i j ht
  apply iS
  apply Subtype.ext
  ext w
  have ht' : (t i).val = (t j).val := congrArg Subtype.val ht
  have all : ∀ A ∈ shape t, (i ∈ A ↔ j ∈ A) := by
    intro A ha
    rcases mem_insert_iff.mp ha with rfl|⟨F,rfl⟩
    · simp
    · change (↑F : Set Cantor) ⊆ (t i).val ↔ (↑F : Set Cantor) ⊆ (t j).val
      rw [ht']
  exact all _ (h (point_belongs_to_shape s w))

theorem cantor_infinite : (univ : Set Cantor).Infinite := by
  let f (n : ℕ) : Cantor := fun k => decide (n=k)
  have hi : Injective f := by
    intro a b h
    have v := congrFun h a
    change decide (a=a) = decide (b=a) at v
    have t : decide (a=a) = true := by simp
    exact (of_decide_eq_true (v.symm.trans t)).symm
  exact (infinite_range_of_injective hi).mono (subset_univ _)

/-- Two truly independent input completions retain precisely the prescribed
finite common reals, with their original labeled columns and exactly the
same finite-meet shape. This is on actual countable sets of Cantor points,
not a supplied shape-extension assertion. -/
theorem two_independent_completions {n : ℕ} (hn : 0 < n) (s : Fin n → Xh)
    (F : Finset Cantor) (support : ∀ r ∈ F, ∃ i, r ∈ (s i).val) :
    ∃ t u : Fin n → Xh, shape t = shape s ∧ shape u = shape s ∧
      (∀ r ∈ F, ∀ i, (r ∈ (t i).val ↔ r ∈ (s i).val) ∧ (r ∈ (u i).val ↔ r ∈ (s i).val)) ∧
      ((⋃ i, (t i).val) ∩ ⋃ i, (u i).val) = (F : Set Cantor) := by
  let p : Pattern n := ⟨shape s,pattern_realized s hn⟩
  let em : Encodable (Bool × Tag p) := Encodable.ofCountable _
  have inf : ((univ : Set Cantor) \ (F : Set Cantor)).Infinite :=
    cantor_infinite.sdiff F.finite_toSet
  let emb := Set.Infinite.natEmbedding _ inf
  let pick (z : Bool × Tag p) := (emb (Encodable.encode z)).val
  have pk : Injective pick := fun _ _ h => Encodable.encode_injective (emb.injective (Subtype.ext h))
  have fresh (z : Bool × Tag p) : pick z ∉ (F : Set Cantor) := (emb (Encodable.encode z)).property.2
  let T (b : Bool) (i : Fin n) : Xh := by
    let Q : Set Cantor := {r | ∃ a : Tag p, i ∈ a.val ∧ r = pick (b,a)}
    have sub : Q ⊆ range (fun a : Tag p => pick (b,a)) := by
      rintro _ ⟨a,_,h⟩
      exact ⟨a,h.symm⟩
    exact ⟨((F : Set Cantor) ∩ (s i).val) ∪ Q, (F.finite_toSet.countable.mono inter_subset_left).union
      ((countable_range _).mono sub)⟩
  have fixed (b : Bool) (r : Cantor) (hr : r ∈ F) (i : Fin n) :
      r ∈ (T b i).val ↔ r ∈ (s i).val := by
    change (r ∈ (F : Set Cantor) ∩ (s i).val ∨ ∃ a : Tag p, i ∈ a.val ∧ r = pick (b,a)) ↔ _
    constructor
    · rintro (⟨_,h⟩|⟨a,_,ha⟩)
      · exact h
      · exact (fresh (b,a) (ha ▸ hr)).elim
    · exact fun e => Or.inl ⟨hr,e⟩
  have newCol (b : Bool) (a : Tag p) :
      pointColumn (fun i => (T b i).val) (pick (b,a)) = a.val := by
    ext i
    change (pick (b,a) ∈ (F : Set Cantor) ∩ (s i).val ∨
      ∃ c : Tag p, i ∈ c.val ∧ pick (b,a) = pick (b,c)) ↔ _
    constructor
    · rintro (⟨no,_⟩|⟨c,hc,pc⟩)
      · exact (fresh (b,a) no).elim
      · exact (Prod.mk.inj (pk pc)).2.symm ▸ hc
    · exact fun h => Or.inr ⟨a,h,rfl⟩
  have eq (b : Bool) : shape (T b) = shape s := by
    apply le_antisymm
    · apply shape_mono_points
      intro r
      by_cases hf : r ∈ F
      · have c : pointColumn (fun i => (T b i).val) r = pointColumn (fun i => (s i).val) r :=
          Set.ext fun i => fixed b r hf i
        rw [c]
        exact point_belongs_to_shape s r
      · by_cases hp : ∃ a : Tag p, r = pick (b,a)
        · obtain ⟨a,rfl⟩ := hp
          rw [newCol]
          exact a.property.1
        · have empty : pointColumn (fun i => (T b i).val) r = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            rintro i (⟨h,_⟩|⟨a,_,h⟩)
            · exact hf h
            · exact hp ⟨a,h⟩
          rw [empty]
          exact mem_insert ∅ _
    · intro A hA
      by_cases ha : A.Nonempty
      · let a : Tag p := ⟨A,hA,ha⟩
        change a.val ∈ shape (T b)
        rw [← newCol b a]
        exact point_belongs_to_shape (T b) (pick (b,a))
      · rw [not_nonempty_iff_eq_empty.mp ha]
        exact mem_insert ∅ _
  refine ⟨T false,T true,eq false,eq true,fun r hr i => ⟨fixed false r hr i,fixed true r hr i⟩,?_⟩
  ext r
  constructor
  · rintro ⟨ht,hu⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    rcases hi with ⟨f,_⟩ | ⟨a,_,ea⟩
    · exact f
    · rcases hj with ⟨f,_⟩ | ⟨b,_,eb⟩
      · exact f
      · exact Bool.noConfusion (Prod.mk.inj (pk (ea.symm.trans eb))).1
  · intro hr
    obtain ⟨i,hi⟩ := support r hr
    exact ⟨mem_iUnion.mpr ⟨i,(fixed false r hr i).mpr hi⟩,
      mem_iUnion.mpr ⟨i,(fixed true r hr i).mpr hi⟩⟩

end IU311ShapeExtension

#print axioms IU311ShapeExtension.shape_preserves_injective
#print axioms IU311ShapeExtension.two_independent_completions

namespace IU311ShapeExtension

theorem two_injective_completions {n : ℕ} (hn : 0 < n) (s : Fin n ↪ Xh)
    (F : Finset Cantor) (support : ∀ r ∈ F, ∃ i, r ∈ (s i).val) :
    ∃ t u : Fin n ↪ Xh, shape t = shape s ∧ shape u = shape s ∧
      (∀ r ∈ F, ∀ i, (r ∈ (t i).val ↔ r ∈ (s i).val) ∧ (r ∈ (u i).val ↔ r ∈ (s i).val)) ∧
      ((⋃ i, (t i).val) ∩ ⋃ i, (u i).val) = (F : Set Cantor) := by
  obtain ⟨t,u,te,ue,hf,hu⟩ := two_independent_completions hn s F support
  exact ⟨⟨t,shape_preserves_injective te.symm.le s.injective⟩,
    ⟨u,shape_preserves_injective ue.symm.le s.injective⟩,te,ue,hf,hu⟩

end IU311ShapeExtension

#print axioms IU311ShapeExtension.two_injective_completions
