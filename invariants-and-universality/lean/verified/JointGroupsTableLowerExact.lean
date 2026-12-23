module
public import SmallCovers

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

/-- A proper ideal of exceptions on the actual index type. -/
structure ExceptionIdeal (I : Type u) where
  sets : Set (Set I)
  empty_mem : ∅ ∈ sets
  downward : ∀ {s t : Set I}, s ⊆ t → t ∈ sets → s ∈ sets
  union_mem : ∀ {s t : Set I}, s ∈ sets → t ∈ sets → s ∪ t ∈ sets
  proper : Set.univ ∉ sets

def CoversOutside {I : Type u} (J : ExceptionIdeal I) (p : I → Prop) : Prop :=
  {i | ¬p i} ∈ J.sets

theorem outside_mono {I : Type u} (J : ExceptionIdeal I) {p r : I → Prop}
    (h : ∀ i, p i → r i) :
    CoversOutside J p → CoversOutside J r :=
  J.downward (fun i hr hp => hr (h i hp))

def JointCover {I : Type u} (J : ExceptionIdeal I)
    {A B : I → Type u} (R : ∀ i, A i → B i → Prop) (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (x : ∀ i, A i) (y : ∀ i, B i) => CoversOutside J (fun i => R i (x i) (y i))) q

theorem joint_cover_of_coding {I : Type u} (J : ExceptionIdeal I)
    {A B D E : I → Type u} {R : ∀ i, A i → B i → Prop} {S : ∀ i, D i → E i → Prop}
    (ask : ∀ i, D i → A i) (read : ∀ i, B i → E i)
    (h : ∀ i x y, R i (ask i x) y → S i x (read i y))
    (q : Cardinal.{u}) :
    JointCover J R q → JointCover J S q :=
  cofinalAt_of_coding (fun x i => ask i (x i)) (fun y i => read i (y i))
    (fun x y hxy => outside_mono J (fun i => h i (x i) (y i)) hxy) q

structure TableCode (X : Type u) (k : Cardinal.{u}) where
  rows : Set k.ord.ToType
  cols : Set k.ord.ToType
  val : rows → cols → X

def TableReceives {X : Type u} {a b : Cardinal.{u}} (A : TableCode X a) (B : TableCode X b) : Prop :=
  ∃ (f : A.rows ↪ B.rows) (g : A.cols ↪ B.cols),
    ∀ i j, B.val (f i) (g j) = A.val i j

def TableCover {I : Type u} (J : ExceptionIdeal I) (X : I → Type u) (a b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (A : TableCode (X i) (a i)) (B : TableCode (X i) (b i)) => TableReceives A B) q

def SetCover {I : Type u} (J : ExceptionIdeal I) (X : I → Type u) (a b : I → Cardinal.{u})
    (q : Cardinal.{u}) : Prop :=
  JointCover J (fun i (A : SmallSubset (X i) (a i)) (B : SmallSubset (X i) (b i)) => A.val ⊆ B.val) q

def TableCode.map {X Y : Type u} {a : Cardinal.{u}} (f : X → Y) (A : TableCode X a) : TableCode Y a :=
  ⟨A.rows,A.cols,fun i j => f (A.val i j)⟩

theorem tableCover_retract {I : Type u} (J : ExceptionIdeal I) {X Y : I → Type u}
    {a b : I → Cardinal.{u}} (e : ∀ i, Y i → X i) (d : ∀ i, X i → Y i)
    (h : ∀ i, Function.LeftInverse (d i) (e i)) (q : Cardinal.{u}) :
    TableCover J X a b q → TableCover J Y a b q := by
  apply joint_cover_of_coding J (fun i => TableCode.map (e i)) (fun i => TableCode.map (d i)) ?_ q
  rintro i x y ⟨f,g,h₂⟩
  exact ⟨f,g,fun j k => (congrArg (d i) (h₂ j k)).trans (h i _)⟩

section OneColumn
variable {X : Type u} {a b : Cardinal.{u}} (s : SmallSubset X a) (ha : ℵ₀ ≤ a)

def rowsEmbedding : s.val ↪ a.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp (s.property.trans_eq (Cardinal.mk_ord_toType _).symm))

def oneColumn : TableCode X a :=
  let z : a.ord.ToType := Classical.choice
    (Cardinal.mk_ne_zero_iff.mp (by
      rw [Cardinal.mk_ord_toType]
      exact (Cardinal.aleph0_pos.trans_le ha).ne'))
  ⟨Set.range (rowsEmbedding s),{z},fun i _ => i.property.choose.val⟩

theorem oneColumn_covers (B : TableCode X b) (h : TableReceives (oneColumn s ha) B) :
    s.val ⊆ Set.range (fun ij : B.rows × B.cols => B.val ij.1 ij.2) := by
  rcases h with ⟨f,g,h⟩
  intro x hx
  let z : s.val := ⟨x,hx⟩
  let i : Set.range (rowsEmbedding s) := ⟨rowsEmbedding s z,⟨z,rfl⟩⟩
  have hi : i.property.choose = z := (rowsEmbedding s).injective i.property.choose_spec
  have hn : Nonempty (oneColumn s ha).cols := by
    unfold oneColumn
    simp
  let j := Classical.choice hn
  exact ⟨(f i,g j),(h i j).trans (congrArg Subtype.val hi)⟩

def tableValues (B : TableCode X b) (hb : ℵ₀ ≤ b) : SmallSubset X b :=
  ⟨Set.range (fun ij : B.rows × B.cols => B.val ij.1 ij.2),Cardinal.mk_range_le.trans (by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul'
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b))
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b))).trans_eq (Cardinal.mul_eq_self hb))⟩
end OneColumn

theorem tableCover_reads_subsets {I : Type u} (J : ExceptionIdeal I) {X : I → Type u}
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (q : Cardinal.{u}) :
    TableCover J X a b q → SetCover J X a b q := by
  exact joint_cover_of_coding J (fun i s => oneColumn s (ha i)) (fun i F => tableValues F (hb i))
    (fun i s F h => oneColumn_covers s (ha i) F h) q

theorem tableCover_both_lower {I : Type u} (J : ExceptionIdeal I) {X : I → Type u}
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i)
    (x y : ∀ i, X i) (hne : ∀ i, x i ≠ y i) (q : Cardinal.{u})
    (h : TableCover J X a b q) :
    TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J X a b q := by
  let e (i : I) (k : ULift.{u} Bool) : X i := if k.down = true then y i else x i
  let d (i : I) (z : X i) : ULift.{u} Bool := ⟨if z = y i then true else false⟩
  have hd (i : I) : Function.LeftInverse (d i) (e i) := by
    rintro ⟨k⟩
    cases k <;> simp [d,e,hne i]
  exact ⟨tableCover_retract J e d hd q h, tableCover_reads_subsets J ha hb q h⟩

#print axioms tableCover_both_lower
#print axioms joint_cover_of_coding
#print axioms tableCover_retract
#print axioms tableCover_reads_subsets
end
end IU.Root.Ch17.JointGroups
