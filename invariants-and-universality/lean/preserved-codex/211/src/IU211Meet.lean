import IU211Lists

/-! Section inclusion, private rows and untagged comparisons. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

def Zero (L : Filter Ω) (A : Family) (S : Set ℕ) :=
  ∀ᶠ x in L, ∀ v, (∃ᶠ y in L, v ∈ A (mix S x y)) → v ∈ sectionList L A S x

def Capture (L : Filter Ω) (A : Family) :=
  ∀ᶠ x in L, ∀ v ∈ A x, ∃ F : Window, v ∈ sectionList L A F x

variable {L : Filter Ω} [CountableInterFilter L] [L.NeBot]
  {A B D : Family} {S T : Set ℕ}

def Regular (L : Filter Ω) (A : Family) :=
  ∃ B : Family, Version B ∧ ∀ᶠ x in L, B x = A x

omit [CountableInterFilter L] [L.NeBot] in
lemma Listed.regular (a : Listed L A) : Regular L A := by
  obtain ⟨k,m,e⟩ := a.enum
  exact ⟨_,read_version m,read_eq e⟩

lemma Regular.sec (a : Regular L A) (t : Theory L) (S : Set ℕ) :
    Regular L (sectionList L A S) := by
  obtain ⟨B,b,e⟩ := a
  exact ⟨_,b.sec t S,sec_congr t S e⟩

omit [CountableInterFilter L] [L.NeBot] in
lemma Regular.count (a : Regular L A) : ∀ᶠ x in L, (A x).Countable := by
  obtain ⟨B,b,e⟩ := a
  filter_upwards [e] with x hx
  rw [← hx]
  exact b.count x

omit [CountableInterFilter L] [L.NeBot] in
lemma Version.sub_test (a : Version A) (b : Version B) (d : Version D) :
    MeasurableSet {x | A x ∩ B x ⊆ D x} := by
  obtain ⟨k,m,c⟩ := a.cover
  have e : {x | A x ∩ B x ⊆ D x} =
      {x | ∀ n, k n x ∈ A x → k n x ∈ B x → k n x ∈ D x} := by
    ext x
    constructor
    · exact fun h n ha hb => h ⟨ha,hb⟩
    · intro h v hv
      obtain ⟨n,rfl⟩ := c _ _ hv.1
      exact h n hv.1 hv.2
  rw [e]
  exact mAll fun n => (a.graph.test measurable_id (m n)).imp
    ((b.graph.test measurable_id (m n)).imp (d.graph.test measurable_id (m n)))

omit [CountableInterFilter L] [L.NeBot] in
lemma pull_sub (t : Theory L) (S : Set ℕ) (a : Regular L A) (b : Regular L B)
    (d : Regular L D) (h : ∀ᶠ x in L, ∀ᶠ y in L,
      A (mix S x y) ∩ B (mix S x y) ⊆ D (mix S x y)) :
    ∀ᶠ x in L, A x ∩ B x ⊆ D x := by
  obtain ⟨A',a,ea⟩ := a
  obtain ⟨B',b,eb⟩ := b
  obtain ⟨D',d,ed⟩ := d
  have q : ∀ᶠ x in L, A' x ∩ B' x ⊆ D' x := by
    apply t.pull S (a.sub_test b d)
    filter_upwards [h,t.push S ea,t.push S eb,t.push S ed] with x hx ha hb hd
    filter_upwards [hx,ha,hb,hd] with y h' ea' eb' ed'
    rwa [ea',eb',ed']
  filter_upwards [q,ea,eb,ed] with x h' ha hb hd
  rwa [← ha,← hb,← hd]

lemma sec_le (t : Theory L) (a : Regular L A) (S : Set ℕ) :
    ∀ᶠ x in L, sectionList L A S x ⊆ A x := by
  have b := a.sec t S
  suffices ∀ᶠ x in L, sectionList L A S x ∩ sectionList L A S x ⊆ A x by
    simpa only [inter_self] using this
  apply pull_sub t S b b a
  filter_upwards [b.count] with x hx
  have h : ∀ᶠ y in L, ∀ v ∈ sectionList L A S x, v ∈ A (mix S x y) :=
    (eventually_countable_ball hx).mpr fun _ hv => hv
  filter_upwards [h] with y hy
  rw [sec_mix (Subset.rfl : S ⊆ S),inter_self]
  exact fun _ hv => hy _ hv

lemma sec_mono (t : Theory L) (a : Regular L A) (sub : S ⊆ T) :
    ∀ᶠ x in L, sectionList L A S x ⊆ sectionList L A T x := by
  filter_upwards [t.push T (sec_le t a S)] with x hx v hv
  exact hx.mono fun y hy => hy (by rwa [sec_mix sub])

/-- Freeze the S-list, testing the second list on fresh rows outside S ∩ T.
The T-section sees the same private rows after replacing S ∩ T by S. -/
lemma private_rows (t : Theory L) (a : Regular L A) (b : Regular L B)
    (z : Zero L B (S ∩ T)) :
    ∀ᶠ x in L, sectionList L A S x ∩ sectionList L B T x ⊆ sectionList L B (S ∩ T) x := by
  apply pull_sub t S (a.sec t S) (b.sec t T) (b.sec t _)
  filter_upwards [(a.sec t S).count,z,t.push (S ∩ T) (sec_le t b T)] with x hx hz ht
  have q : ∀ᶠ y in L, ∀ v ∈ sectionList L A S x,
      v ∈ B (mix (S ∩ T) x y) → v ∈ sectionList L B (S ∩ T) x := by
    apply (eventually_countable_ball hx).mpr
    intro v _
    by_cases h : v ∈ sectionList L B (S ∩ T) x
    · exact Eventually.of_forall fun _ _ => h
    have hn : ∀ᶠ y in L, v ∉ B (mix (S ∩ T) x y) := by
      by_contra n
      exact h (hz v n)
    exact hn.mono fun _ e h' => (e h').elim
  filter_upwards [ht,q] with y hy hq
  have e : sectionList L B T (mix S x y) = sectionList L B T (mix (S ∩ T) x y) :=
    sec_dep L B T fun i hi => by simp [mix,hi]
  rw [sec_mix (Subset.rfl : S ⊆ S),sec_mix inter_subset_left,e]
  exact fun v h => hq v h.1 (hy h.2)

lemma meet (t : Theory L) (a : Regular L A) (z : Zero L A (S ∩ T)) :
    ∀ᶠ x in L, sectionList L A S x ∩ sectionList L A T x = sectionList L A (S ∩ T) x := by
  filter_upwards [private_rows t a a z,sec_mono t a (inter_subset_left (s := S) (t := T)),
    sec_mono t a (inter_subset_right (s := S) (t := T))] with x h u v
  exact Subset.antisymm h (subset_inter u v)

omit [CountableInterFilter L] in
lemma sec_all (L : Filter Ω) [L.NeBot] (B : Family) : sectionList L B univ = B := by
  have e (x y) : mix univ x y = x := by funext i; simp [mix]
  funext x
  ext v
  simp [sectionList,e]

lemma common (t : Theory L) (a : Regular L A) (b : Regular L B) (z : Zero L B S) :
    ∀ᶠ x in L, sectionList L A S x ∩ B x ⊆ sectionList L B S x := by
  have h := private_rows (S := S) (T := univ) t a b (by simpa using z)
  simpa only [sec_all,inter_univ] using h

end InvariantsUniversality.RowCore
