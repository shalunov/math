import IU981Base
import IUPrintedCompactChoice9697Fused

/-! Theorem 9.8.1 (InvariantChoice.tex, lines 2423–2430).
A joint Gδ gives continuous open-layer names. Compile these names into
the public raw Borel syntax using the same rectangles and decoder. -/
namespace InvariantsUniversality.DoubleLarge
open Set CompactIncompatibility.TreeLower
open scoped Classical

abbrev Layers := ℕ → B

/-- Zero emits the empty set. Every other digit emits a basic rectangle. -/
def tile : ℕ → GateAlphabet
  | 0 => .inl (.some .empty)
  | k+1 => .inr ((Encodable.decode k).getD ([], []))

theorem tile_zero : gateBase (tile 0) = ∅ := rfl

theorem tile_rectangle (r : BaireRectangle) :
    gateBase (tile (Encodable.encode r + 1)) = baireRectangle r := by
  simp only [tile, Encodable.encodek, Option.getD_some]
  rfl

theorem open_tile (k : ℕ) : IsOpen (gateBase (tile k)) := by
  cases k with
  | zero => rw [tile_zero]; exact isOpen_empty
  | succ k => exact baireRectangle_basis.isOpen ⟨(Encodable.decode k).getD ([], []), rfl⟩

def layer (g : Layers) (n : ℕ) : Set (B × B) := ⋃ k, gateBase (tile (g n k))

def field (g : Layers) : Set (B × B) := ⋂ n, layer g n

theorem open_layer (g : Layers) (n : ℕ) : IsOpen (layer g n) :=
  isOpen_iUnion fun _ => open_tile _

theorem joint_layer (n : ℕ) : IsOpen {p : Layers × B × B | p.2 ∈ layer p.1 n} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨g, x⟩ hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show x ∈ layer g n from hx)
  have hd : Continuous (fun f : Layers => f n k) :=
    (continuous_apply k).comp (continuous_apply n)
  refine ⟨{f : Layers | f n k = g n k} ×ˢ gateBase (tile (g n k)), ?_,
    ((isOpen_discrete {g n k}).preimage hd).prod (open_tile _), rfl, hk⟩
  rintro ⟨f, y⟩ ⟨he, hy⟩
  change f n k = g n k at he
  change y ∈ layer f n
  exact mem_iUnion.mpr ⟨k, by rw [he]; exact hy⟩

/-- Enumerate all parameter cylinders paired with output rectangles.
Only cylinders belonging to the given open layer can emit a rectangle. -/
theorem name_joint (S : Set (B × B × B)) (hS : IsGδ S) :
    ∃ f : B → Layers, Continuous f ∧ ∀ a : B, field (f a) = {p | (a, p) ∈ S} := by
  obtain ⟨U, hU, rfl⟩ := hS.eq_iInter_nat
  obtain ⟨t, ht⟩ := exists_surjective_nat (List ℕ × BaireRectangle)
  let D (n k : ℕ) : Set B :=
    if wordCylinder (t k).1 ×ˢ baireRectangle (t k).2 ⊆ U n
    then wordCylinder (t k).1 else ∅
  have hD (n k : ℕ) : IsClopen (D n k) := by
    unfold D
    split
    · exact wordCylinder_clopen _
    · exact isClopen_empty
  let f : B → Layers := fun a n k =>
    if a ∈ D n k then Encodable.encode (t k).2 + 1 else 0
  refine ⟨f, continuous_pi fun n => continuous_pi fun k => ?_, ?_⟩
  · apply Continuous.if _ continuous_const continuous_const
    intro a ha
    change a ∈ frontier (D n k) at ha
    rw [(hD n k).frontier_eq] at ha
    exact False.elim ha
  · intro a
    ext p
    simp only [field, layer, mem_iInter, mem_iUnion, mem_ofPred_eq]
    apply forall_congr'
    intro n
    constructor
    · rintro ⟨k, hk⟩
      by_cases ha : a ∈ D n k
      · simp only [f, ite_eq_left ha, tile_rectangle] at hk
        unfold D at ha
        split at ha
        · rename_i hsub
          exact hsub ⟨ha, hk⟩
        · exact False.elim ha
      · simp only [f, ite_eq_right ha, tile_zero, notMem_empty] at hk
    · intro hp
      obtain ⟨_, ⟨_, ⟨w, rfl⟩, _, ⟨r, rfl⟩, rfl⟩, ⟨hw, hr⟩, hsub⟩ :=
        (wordCylinder_basis.prod baireRectangle_basis).mem_nhds_iff.mp ((hU n).mem_nhds hp)
      obtain ⟨k, hk⟩ := ht (w, r)
      have ha : a ∈ D n k := by simpa only [D, hk, ite_eq_left hsub] using hw
      refine ⟨k, ?_⟩
      simpa only [f, ite_eq_left ha, tile_rectangle, hk] using hr

local instance : TopologicalSpace GateAlphabet := ⊥
local instance : DiscreteTopology GateAlphabet := ⟨rfl⟩

theorem raw_field : ∃ r : Layers → B, Continuous r ∧
    ∀ g, ∃ h : rawValid (interpretTags gateTag (r g)),
      decodeRoot gateBase (interpretTags gateTag (r g)) h = field g := by
  let c (g : Layers) := meetSyntax fun n =>
    CompactIncompatibility.TreeLower.join fun k => leaf (tile (g n k))
  refine ⟨packGate ∘ c, packGate_continuous.comp ?_, ?_⟩
  · unfold c meetSyntax
    apply continuous_negate
    apply continuous_join
    intro n
    apply continuous_negate
    apply continuous_join
    intro k
    exact continuous_leaf ((continuous_of_discreteTopology (f := tile)).comp
      ((continuous_apply k).comp (continuous_apply n)))
  · intro g
    rw [Function.comp_apply, packGate_interpret]
    have h (n k : ℕ) := raw_valid_leaf (tile (g n k))
    refine ⟨raw_valid_meet (fun n => raw_valid_join (h n)), ?_⟩
    unfold c field
    rw [decodeRoot_meet _ _ (fun n => raw_valid_join (h n))]
    apply iInter_congr
    intro n
    rw [decodeRoot_join _ _ (h n)]
    exact iUnion_congr fun k => decodeRoot_leaf _ _

#print axioms open_layer
#print axioms joint_layer
#print axioms name_joint
#print axioms raw_field

end InvariantsUniversality.DoubleLarge
