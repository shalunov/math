import SharpMarkedTransitive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpListSet (V : ZFCModel.{0}) : List V.obj → V.obj
  | [] => V.empty
  | x :: xs => V.sUnion (V.pair (V.singleton x) (sharpListSet V xs))

theorem sharp_list_set_iff (V : ZFCModel.{0}) (xs : List V.obj) (x : V.obj) :
    V.mem x (sharpListSet V xs) ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (V.laws.empty_spec x h).elim,fun h => (List.not_mem_nil h).elim⟩
  | cons a as ih =>
    change V.mem x (V.sUnion (V.pair (V.singleton a) (sharpListSet V as))) ↔ _
    rw [V.laws.union_spec,List.mem_cons]
    constructor
    · rintro ⟨z,m,h⟩
      rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
      · exact .inl (((V.laws.pair_spec _ _ _).mp h).elim id id)
      · exact .inr (ih.mp h)
    · rintro (rfl|h)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),ih.mpr h⟩

theorem sharp_tag_injective (V : ZFCModel.{0}) : Function.Injective (sharpTag V) :=
  fun _ _ e => Classical.byContradiction (fun h => sharp_distinct_tags V h e)

def sharpEdgeLiteral (V : ZFCModel.{0}) (T : List (Nat × Nat × Nat)) : V.obj :=
  sharpListSet V (T.map fun (t,i,j) => V.ordered (sharpTag V t) (V.ordered (sharpTag V i) (sharpTag V j)))

/-- Actual total internal tagged graph realizing exactly a finite external
list of typed natural labels, with no extra nonstandard-coordinate edges. -/
theorem sharp_finite_literal_table (V : ZFCModel.{0})
    {P : V.obj} (p : V.Product V.omega V.omega P) (T : List (Nat × Nat × Nat)) :
    ∃ e, V.Map e V.omega (V.power P) ∧
      ∀ t i j, (sharpTagAt V e t i j ↔
        ∃ a b c, (a,b,c) ∈ T ∧ t = sharpTag V a ∧ i = sharpTag V b ∧ j = sharpTag V c) := by
  obtain ⟨e,em,read⟩ := sharp_old_padded_tables (sharpEdgeLiteral V T) V.omega P p
  refine ⟨e,em,?_⟩
  intro t i j
  constructor
  · intro h
    obtain ⟨ht,hi,hj⟩ := sharp_tag_index_range p em h
    have belong := ((read _ _ _ ht hi hj).mp h).2
    unfold sharpEdgeLiteral at belong
    obtain ⟨⟨a,b,c⟩,abc,eq⟩ := List.mem_map.mp ((sharp_list_set_iff _ _ _).mp belong)
    obtain ⟨e1,er⟩ := ordered_inj (M := V) eq
    obtain ⟨e2,e3⟩ := ordered_inj (M := V) er
    exact ⟨a,b,c,abc,e1.symm,e2.symm,e3.symm⟩
  · rintro ⟨a,b,c,h,rfl,rfl,rfl⟩
    have ha := sharp_tag_natural V a
    have hb := sharp_tag_natural V b
    have hc := sharp_tag_natural V c
    exact (read _ _ _ ha hb hc).mpr ⟨hb,(sharp_list_set_iff _ _ _).mpr
      (List.mem_map.mpr ⟨(a,b,c),h,rfl⟩)⟩

def sharpRankLiteral (V : ZFCModel.{0}) (R : List (Nat × Nat)) : V.obj :=
  sharpListSet V (R.map fun (i,j) => V.ordered (sharpTag V i) (sharpTag V j))

/-- Literally pad a finite checked rank prescription by the distinguished
zero value. This is a map on all original internal naturals. -/
theorem sharp_finite_literal_rank (V : ZFCModel.{0}) (R : List (Nat × Nat))
    (functional : ∀ i j k, (i,j) ∈ R → (i,k) ∈ R → j = k) :
    ∃ f, V.Map f V.omega V.omega ∧
      (∀ i j, (i,j) ∈ R → V.atPair f (sharpTag V i) (sharpTag V j)) := by
  let B := sharpRankLiteral V R
  have er (x y : V.obj) : V.atPair B x y ↔
      ∃ i j, (i,j) ∈ R ∧ x = sharpTag V i ∧ y = sharpTag V j := by
    change V.mem (V.ordered x y) B ↔ _
    unfold B sharpRankLiteral
    rw [sharp_list_set_iff]
    constructor
    · rintro h
      obtain ⟨⟨i,j⟩,ij,e⟩ := List.mem_map.mp h
      obtain ⟨x',y'⟩ := ordered_inj (M := V) e
      exact ⟨i,j,ij,x'.symm,y'.symm⟩
    · rintro ⟨i,j,h,rfl,rfl⟩
      exact List.mem_map.mpr ⟨(i,j),h,rfl⟩
  obtain ⟨f,fr⟩ := V.relate V.omega V.omega (push B (V.env V.empty))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨
      (¬ ∃ y, V.atPair (s 2) (s 0) y) ∧ s 1 = s 3) (by int16410)
  change V.Rel V.omega V.omega f (fun x y => V.atPair B x y ∨
    (¬ ∃ y, V.atPair B x y) ∧ y = V.empty) at fr
  obtain ⟨fm,_⟩ := fr.map (fun x _ => by
    by_cases hy : ∃ y, V.atPair B x y
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨i,j,ij,rfl,rfl⟩ := (er _ _).mp hy
      refine ⟨_,sharp_tag_natural V j,.inl hy,?_⟩
      rintro y _ (hy'|⟨no,_⟩)
      · obtain ⟨i',j',ij',eq,rfl⟩ := (er _ _).mp hy'
        have iq := sharp_tag_injective V eq
        subst i'
        exact congrArg (sharpTag V) (functional _ _ _ ij' ij)
      · exact (no ⟨_,hy⟩).elim
    · exact ⟨_,V.laws.infinity.1.1,.inr ⟨hy,rfl⟩,fun y _ h =>
        h.elim (fun e => (hy ⟨y,e⟩).elim) And.right⟩)
  exact ⟨f,fm,fun i j h => (fr.2 _ _ (sharp_tag_natural V i) (sharp_tag_natural V j)).mpr
    (.inl ((er _ _).mpr ⟨i,j,h,rfl,rfl⟩))⟩

end IU13B2.Dyadic.InternalTree.Loom
