import IU1083Conventional

/-! The cleanup operation used in Cohen preservation. A partial graph
contains solutions to the tag equations on a domain closed under children.
Both the collection of graphs and the individual output sets are bounded
by sets of the very same model. -/
noncomputable section
namespace IU1083.FO.Clean
open IU1082 IUActualGroundForcing ZFSet Represented
variable {M C E F a b : Z} {n : ℕ}

def Out (M C E F a z : Z) : Prop :=
  ∃ u ∈ M, ∃ p ∈ C, ∃ v ∈ M, ∃ q ∈ M,
    pair u p ∈ a ∧ pair u v ∈ F ∧ pair p q ∈ E ∧ z = pair v q

def Fact (M C E F a b : Z) : Prop :=
  (∀ u ∈ M, Compute.child C a u → ∃ v ∈ M, pair u v ∈ F) ∧
  (∀ z ∈ M, z ∈ b ↔ Out M C E F a z)

def Sol (M C E F : Z) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, pair a b ∈ F → Fact M C E F a b

theorem formula (c e f a z : Fin n) :
    Represented (fun M t => Out M (t c) (t e) (t f) (t a) (t z)) := by
  unfold Out
  apply Represented.some
  apply existsIn
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairMem
  apply both
  · apply pairMem
  apply both
  · apply pairMem
  apply pairEq

theorem solution (c e f : Fin n) : Represented (fun M t => Sol M (t c) (t e) (t f)) := by
  unfold Sol Fact
  apply every
  apply every
  apply arr
  · apply pairMem
  apply both
  · apply every
    apply arr
    · apply Compute.child_def
    apply Represented.some
    apply pairMem
  apply every
  apply equiv
  · apply member
  apply formula

def Done (M C E u F : Z) := Sol M C E F ∧ ∃ v ∈ M, pair u v ∈ F

theorem collect : ∀ᶠ M in finiteZFC, ∀ B : Base M, ∀ E ∈ M, ∀ X ∈ M, ∃ Y ∈ M,
    (∀ F ∈ Y, Sol M B.P.carrier E F) ∧
    ∀ u ∈ X, (∃ F ∈ M, Done M words E u F) → ∃ F ∈ Y, Done M words E u F := by
  have h : Represented (fun M (e : Env 4) => Done M (e 3) (e 2) (e 1) (e 0)) := by
    unfold Done
    apply both
    · apply solution
    apply Represented.some
    apply pairMem
  filter_upwards [h.coll,(solution (n := 3) 2 1 0).sep] with M c s B E he X hx
  have t := (nilIn.push B.nodes_in).push he
  obtain ⟨Y,hy,k⟩ := c _ t X hx
  have hs := s _ t Y hy
  refine ⟨_,hs,fun F hf => (mem_sep.mp hf).2,fun u hu g => ?_⟩
  obtain ⟨F,hf,e⟩ := k u hu g
  exact ⟨F,mem_sep.mpr ⟨hf,e.1⟩,e⟩

theorem evaluate : ∀ᶠ M in finiteZFC, ∀ B : Base M, ∀ E ∈ M, ∀ F ∈ M, ∀ a ∈ M,
    ∃ b ∈ M, ∀ z ∈ M, z ∈ b ↔ Out M B.P.carrier E F a z := by
  filter_upwards [ground,(formula (n := 5) 4 3 2 1 0).sep] with M g s B E he F hf a ha
  have h := s _ ((((nilIn.push B.nodes_in).push he).push hf).push ha) _
    (g.prod (FO.child_mem hf g) (FO.child_mem he g))
  refine ⟨_,h,fun z _ => mem_sep.trans ?_⟩
  refine ⟨fun t => t.2,fun t => ⟨?_,t⟩⟩
  change Out M words E F a z at t
  obtain ⟨_,_,_,_,_,_,_,_,_,k,l,rfl⟩ := t
  exact pair_mem_prod.mpr ⟨right_bound k,right_bound l⟩

theorem graph_dom : ∀ᶠ M in finiteZFC, ∀ F ∈ M,
    ∃ X ∈ M, ∀ u, u ∈ X ↔ ∃ v, pair u v ∈ F := by
  have h : Represented (fun M (e : Env 2) => ∃ v ∈ M, pair (e 0) v ∈ e 1) := by
    apply Represented.some
    apply pairMem
  filter_upwards [basic,ground,h.sep] with M b g s F hf
  refine ⟨_,s _ (nilIn.push hf) _ (FO.child_mem hf g),fun u => mem_sep.trans ?_⟩
  exact ⟨fun ⟨_,v,_,k⟩ => ⟨v,k⟩,fun ⟨v,k⟩ =>
    ⟨child_bound k,v,(components b.trans hf k).2,k⟩⟩

end IU1083.FO.Clean
