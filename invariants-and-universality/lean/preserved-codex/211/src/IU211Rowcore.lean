import IU211Pieces

/-! Least-Supports.tex 19–32, 60–82. ZFC, simultaneously over rows and lists. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

variable {κ ι : Type*} {part : ℕ → κ} {L : Filter Ω} {Q : Set (Set ℕ)}
  {A B : Family} {x : Ω} {v : C}

/-- All Borel enumerations can be chosen before the common exceptional set. -/
def Versions (L : Filter Ω) (Q : Set (Set ℕ)) (A : Family) :=
  ∃ b : heads Q → Bank, (∀ S n, Measurable (b S n) ∧ DependsOn (b S n) S.val) ∧
    ∀ᶠ x in L, ∀ S : heads Q, range (fun n => b S n x) = padded (sectionList L A S.val) x

lemma versions [CountableInterFilter L] [L.NeBot]
    (t : Theory L) (a : Listed L A) (c : Q.Countable) : Versions L Q A := by
  have := (count_heads c).to_subtype
  choose b m h using fun S : heads Q => conditional_versions a t S.val
  exact ⟨b,m,eventually_countable_forall.mpr h⟩

/-- Borel versions for the differences themselves on the actual finite heads. -/
lemma piece_versions [CountableInterFilter L] [L.NeBot] (t : Theory L)
    (a : Listed L A) (F : Window) : OnRows L (piece L A F) F := by
  obtain ⟨B,b,e⟩ := a.regular
  have h (E : Window) := b.sec t E
  have w : Version (piece L B F) := by
    constructor
    · have m (E : Window) : MeasurableSet {z : Ω × C | z.2 ∈ sectionList L B E z.1} :=
        (h E).graph
      have q : {z : Ω × C | z.2 ∈ piece L B F z.1} =
          {z : Ω × C | z.2 ∈ sectionList L B F z.1} \
          ⋃ E : Window, ⋃ (_ : E ⊂ F), {z : Ω × C | z.2 ∈ sectionList L B E z.1} := by
        ext z
        simp [piece]
      unfold Graph
      rw [q]
      exact (m F).diff (MeasurableSet.iUnion fun E => MeasurableSet.iUnion fun _ => m E)
    · obtain ⟨k,m,c⟩ := (h F).cover
      exact ⟨k,m,fun y u hu => c y u hu.1⟩
  obtain ⟨k,m,d⟩ := w.enumerate (L := L) (piece_dep ..)
  have eq : ∀ᶠ y in L, ∀ E : Window, sectionList L B E y = sectionList L A E y :=
    eventually_countable_forall.mpr fun E => sec_congr t E e
  refine ⟨k,m,?_⟩
  filter_upwards [d,eq] with y hy he
  simp only [hy,padded,piece,he]

lemma splits [CountableInterFilter L] [L.NeBot] (t : Theory L)
    (a : Listed L A) (c : Q.Countable) (cap : Capture L A)
    (z : ∀ S ∈ heads Q, ∀ T ∈ heads Q, Zero L A (S ∩ T)) :
    ∀ᶠ x in L, Splits L Q A x := by
  have hc := count_heads c
  have inc : ∀ᶠ x in L, ∀ S ∈ heads Q, sectionList L A S x ⊆ A x :=
    (eventually_countable_ball hc).mpr fun S _ => sec_le t a.regular S
  have mon : ∀ᶠ x in L, ∀ S ∈ heads Q, ∀ T ∈ heads Q,
      S ⊆ T → sectionList L A S x ⊆ sectionList L A T x := by
    refine (eventually_countable_ball hc).mpr fun S _ =>
      (eventually_countable_ball hc).mpr fun T _ => ?_
    by_cases u : S ⊆ T
    · exact (sec_mono t a.regular u).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ e => (u e).elim
  have mt : ∀ᶠ x in L, ∀ S ∈ heads Q, ∀ T ∈ heads Q,
      sectionList L A S x ∩ sectionList L A T x = sectionList L A (S ∩ T) x :=
    (eventually_countable_ball hc).mpr fun S s => (eventually_countable_ball hc).mpr fun T u =>
      meet t a.regular (z S s T u)
  filter_upwards [cap,inc,mon,mt] with y h i n m
  exact split_of h i n m

/-- Every common label has one literal least set of rows. -/
def Agree (L : Filter Ω) (Q : Set (Set ℕ)) (A B : Family) (x : Ω) :=
  ∀ v ∈ A x, v ∈ B x → ∃! F : Window, Least L Q A x v F ∧ Least L Q B x v F

lemma agree_of (a : Splits L Q A x) (b : Splits L Q B x)
    (ab : ∀ F : Window, sectionList L A F x ∩ B x ⊆ sectionList L B F x)
    (ba : ∀ F : Window, sectionList L B F x ∩ A x ⊆ sectionList L A F x) :
    Agree L Q A B x := by
  intro v ha hb
  obtain ⟨F,hF⟩ := mem_iUnion.mp (a.whole ▸ ha : v ∈ ⋃ F, piece L A F x)
  obtain ⟨E,hE⟩ := mem_iUnion.mp (b.whole ▸ hb : v ∈ ⋃ E, piece L B E x)
  have p := (a.least _ _).mp hF
  have q := (b.least _ _).mp hE
  have eq : F = E := Finset.Subset.antisymm
    (Finset.coe_subset.mp (p.2 _ (fin_head Q E) (ba E ⟨q.1,ha⟩)))
    (Finset.coe_subset.mp (q.2 _ (fin_head Q F) (ab F ⟨p.1,hb⟩)))
  subst E
  exact ⟨F,⟨p,q⟩,fun _ h => h.1.unique p⟩

/-- The pointwise conclusions share one typical set across all indices and all
prescribed heads. The explicit enumerators admit their own simultaneous choice. -/
structure Rowcore (L : Filter Ω) (Q : Set (Set ℕ)) (A : ι → Family) : Prop where
  borel : ∀ i, Versions L Q (A i)
  differences : ∀ i F, OnRows L (piece L (A i) F) F
  typical : ∀ᶠ x in L, (∀ i, Splits L Q (A i) x) ∧
    (∀ i j, Agree L Q (A i) (A j) x) ∧
    (∀ i j, ∀ S ∈ heads Q, sectionList L (A i) S x ∩ A j x ⊆ sectionList L (A j) S x)

variable [Countable ι] {D : ι → Family}

lemma assemble [CountableInterFilter L] [L.NeBot] (t : Theory L)
    (a : ∀ i, Listed L (D i)) (c : Q.Countable) (cap : ∀ i, Capture L (D i))
    (z : ∀ i, ∀ S ∈ heads Q, ∀ T ∈ heads Q, Zero L (D i) (S ∩ T)) :
    Rowcore L Q D := by
  refine ⟨fun i => versions t (a i) c,fun i => piece_versions t (a i),?_⟩
  have sp : ∀ᶠ x in L, ∀ i, Splits L Q (D i) x :=
    eventually_countable_forall.mpr fun i => splits t (a i) c (cap i) (z i)
  have cm : ∀ᶠ x in L, ∀ i j, ∀ S ∈ heads Q,
      sectionList L (D i) S x ∩ D j x ⊆ sectionList L (D j) S x :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j =>
      (eventually_countable_ball (count_heads c)).mpr fun S s =>
        common t (a i).regular (a j).regular (by simpa only [inter_self] using z j S s S s)
  filter_upwards [sp,cm] with y h m
  exact ⟨h,fun i j => agree_of (h i) (h j) (fun F => m i j _ (fin_head Q F))
    (fun F => m j i _ (fin_head Q F)),m⟩

/-- Printed Theorem 2.1.1, probability, arbitrary simultaneous rowwise finite changes. -/
theorem rowcore_bit_probability (a : ∀ i, Listed (ae μ) (D i)) (inv : ∀ i, BitChanges (D i))
    (c : Q.Countable) : Rowcore (ae μ) Q D :=
  assemble prob_theory a c (fun i => prob_bit_capture (a i) (inv i))
    (fun i _ _ _ _ => prob_bit_zero (a i) (inv i) _)

/-- Printed Theorem 2.1.1, category, arbitrary simultaneous rowwise finite changes. -/
theorem rowcore_bit_category (a : ∀ i, Listed (residual Ω) (D i)) (inv : ∀ i, BitChanges (D i))
    (c : Q.Countable) : Rowcore (residual Ω) Q D := by
  have := res_ne
  exact assemble cat_theory a c (fun i => cat_bit_capture (a i) (inv i))
    (fun i _ _ _ _ => cat_bit_zero (a i) (inv i) _)

lemma finite_head {S : Set ℕ} (h : S ∈ heads ∅) : S.Finite := h.resolve_right id

/-- Printed Theorem 2.1.1, probability, any partition into infinite parts. -/
theorem rowcore_perm_probability (inf : ∀ i, {j | part j = part i}.Infinite)
    (a : ∀ i, Listed (ae μ) (D i)) (inv : ∀ i, ByParts part (D i)) :
    Rowcore (ae μ) ∅ D :=
  assemble prob_theory a countable_empty (fun i => prob_part_capture inf (a i) (inv i))
    (fun i _ s T _ => prob_part_zero inf (a i) (inv i) ((finite_head s).inter_of_left T))

/-- Printed Theorem 2.1.1, category, any partition into infinite parts. -/
theorem rowcore_perm_category (inf : ∀ i, {j | part j = part i}.Infinite)
    (a : ∀ i, Listed (residual Ω) (D i)) (inv : ∀ i, ByParts part (D i)) :
    Rowcore (residual Ω) ∅ D := by
  have := res_ne
  exact assemble cat_theory a countable_empty (fun i => cat_part_capture inf (a i) (inv i))
    (fun i _ s T _ => cat_part_zero inf (a i) (inv i) ((finite_head s).inter_of_left T))

end InvariantsUniversality.RowCore
