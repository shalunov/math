import IU4102PrefixSections
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V] {w a I z o e N X p S k u v g p₄ p₅ D : V}

/-- In a generic pair of diagrams, replace the common rows below k by
those of a generic diagram T. Each diagram retains all its own rows from
k onwards, and the resulting pair passes the prescribed tests. -/
theorem IndependentChart.outerSections (H : ZF V) (hw : omega w) (ha : ord a) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S g p₄ p₅) (ka : k ∈ a) (test : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ r Y₀ Y₁, Passes w A r → val p₄ r Y₀ → val p₅ r Y₁ →
      RawBelow Y₀ Y₁ k ∧ ∃ B, RealTests w B ∧ ∀ l T, val p l T → Passes w B l →
        ∃ r' Y₀' Y₁', Passes w D r' ∧ val p₄ r' Y₀' ∧ val p₅ r' Y₁' ∧
          RawBelow T Y₀' k ∧ RawBelow T Y₁' k ∧ RawAfter a Y₀ Y₀' k ∧ RawAfter a Y₁ Y₁' k := by
  have prod := pair'.splice.product
  have sw : sub S w := fun j js => ((mask j).mp js).1
  obtain ⟨A,ga,get⟩ := prod.prefixSections H hw ad sw test
  refine ⟨A,ga,?_⟩
  intro r Y₀ Y₁ pass r₀ r₁
  obtain ⟨x,rx,x₀⟩ := (pair'.fst r Y₀).mp r₀
  obtain ⟨y,ry⟩ := total prod.snd (typed prod.fst rx).1
  obtain ⟨Y,yY⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨low,high⟩ := (pair'.evaluate H hw num bank chart mask (ha.1 k ka) rx ry x₀ yY).2 Y₁ r₁
  obtain ⟨B,gb,replace⟩ := get r x y pass rx ry
  refine ⟨low,B,gb,?_⟩
  intro l T lt pl
  obtain ⟨x',r',join,rx',ry',pass'⟩ := replace l (typed chart.fn lt).1 pl
  obtain ⟨Y₀',x₀'⟩ := total chart.fn join.1
  obtain ⟨Y₁',r₁'⟩ := total pair'.graphs.2 (typed prod.fst rx').1
  obtain ⟨r₀',read⟩ := pair'.evaluate H hw num bank chart mask (ha.1 k ka) rx' ry' x₀' yY
  obtain ⟨low',high'⟩ := read Y₁' r₁'
  obtain ⟨head,tail⟩ := chart.splice H hw num bank mask (ha.1 k ka) lt x₀ x₀' join
  exact ⟨r',Y₀',Y₁',pass',r₀',r₁',head,head.trans low',tail,
    fun i ia ik f => (high i ia ik f).symm.trans (high' i ia ik f)⟩

#print axioms IndependentChart.outerSections

end IU4102.Native
