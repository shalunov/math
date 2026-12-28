import IU4102IndependentChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p u₀ u₁ S g p₀ p₁ k r x y D T B e : V}

/-- The right projection of the actual common-prefix pair chart has the
real physical right tail at every rank at or above the split. The raw
right input itself need not share the left prefix. -/
theorem IndependentChart.actualRightSuffix (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pc : IndependentChart w X p u₀ u₁ S g p₀ p₁) (ka : sub k a)
    (rx : val u₀ r x) (ry : val u₁ r y) (xd : val p x D)
    (yt : val p y T) (rb : val p₁ r B) :
    RawBelow D B k ∧ RawAfter a T B k := by
  obtain ⟨b,rg,gb⟩ := (pc.snd _ _).mp rb
  exact chart.splice H hw num bank mask ka xd yt gb ((pc.splice.atPair rx ry).mp rg)

variable {b : V}

theorem IndependentChart.actualRightAtSplit (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pc : IndependentChart w X p u₀ u₁ S g p₀ p₁) (ka : k ∈ a) (ha : ord a)
    (rx : val u₀ r x) (ry : val u₁ r y) (xd : val p x D) (yt : val p y T)
    (rb : val p₁ r B) : val T k b ↔ val B k b :=
  (pc.actualRightSuffix H hw num bank chart mask (ha.1 _ ka) rx ry xd yt rb).2
    k ka (noSelfMem H k) b

/-- Exact equality with an unspliced right diagram requires agreement
below the split; it is not silently inferred merely from being the
right side of the product. -/
theorem IndependentChart.actualRightIfAligned (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pc : IndependentChart w X p u₀ u₁ S g p₀ p₁) (ka : sub k a)
    (rx : val u₀ r x) (ry : val u₁ r y) (xd : val p x D) (yt : val p y T)
    (rb : val p₁ r B) : B = T ↔ RawBelow D T k := by
  obtain ⟨left,right'⟩ := pc.actualRightSuffix H hw num bank chart mask ka rx ry xd yt rb
  refine ⟨fun h => h ▸ left,fun h => ?_⟩
  have tb := (chart.space B).mp ((typed pc.graphs.2 rb).2)
  have tt := (chart.space T).mp ((typed chart.fn yt).2)
  apply graphValUnique H tb.family tt.family
  intro i f
  by_cases ik : i ∈ k
  · exact (left i ik f).symm.trans (h i ik f)
  by_cases ia : i ∈ a
  · exact (right' i ia ik f).symm
  exact iff_of_false (fun vb => ia (typed tb.family vb).1) (fun vt => ia (typed tt.family vt).1)

#print axioms IndependentChart.actualRightSuffix
#print axioms IndependentChart.actualRightAtSplit
#print axioms IndependentChart.actualRightIfAligned
end IU4102.Native
