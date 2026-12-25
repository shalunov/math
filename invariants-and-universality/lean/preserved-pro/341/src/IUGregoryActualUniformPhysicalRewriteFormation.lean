import IUGregoryActualUniformPhysicalRewriteSound
import IUGregoryActualNativeTypedMarkCore

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- All actual operation-specific formation is atomic. The
common unary and conjunction construction executes on the same
actual dependency graph regardless of the atomic interpretation. -/
theorem FixedLowerTypedMarkedKey.native_local_of_atomic_witness
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base x c g : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (atomic : ℕ→ℕ→ℕ→Prop)
    (atomWitness : ∀ d root k l (args : Fin k→Fin (base+d)),
      TypedRawAtomTape (E:=E) nums root (nums 0) l args→
      RawBank.OriginalNumeralSymbol nums k l→∃ y w,atomic root y w)
    (h : FixedLowerTypedMarkedKey E nums B base x)
    (hChild : ∀ z,rawMem E z c ↔ DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3) z x)
    (hGraph : RawRunGraphOn (rawMem E) c g) :
    ∃ y w,RawPhysicalSyntaxRewriteStep (rawMem E) (nums 1) (nums 2) (nums 3) atomic x c g y w := by
  let R := rawMem E
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  obtain ⟨depth,typed,marked⟩ := h
  revert marked hChild
  cases typed with
  | @atomNode _ _ k label args stamp =>
    intro hChild marked
    have isMarked : RawBank.OriginalNumeralSymbol nums k label :=
      marked.root ((parser.2 (base+depth) x).1 k label args stamp)
    obtain ⟨y,w,hAtom⟩ := atomWitness depth x k label args stamp isMarked
    obtain ⟨front,hTag⟩ := stamp.has_tag
    have noChildren (z : ℕ) (hz : R z c) : False := by
      have hc := (DirectPhysicalChild.at_pair hTag).mp ((hChild z).mp hz)
      simpa [ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)] using hc
    exact ⟨y,w,Or.inl ⟨noChildren,hAtom⟩⟩
  | @negNode _ _ body hp _ =>
    intro hChild _
    have hc (z : ℕ) : R z c ↔ z=body :=
      (hChild z).trans (by
        simpa [ne 1 3 (by decide)] using
          (DirectPhysicalChild.at_pair (neg:=nums 1) (binder:=nums 2) (conjunct:=nums 3) (a:=z) hp))
    obtain ⟨y,w,hLocal⟩ := actual_unary_rewrite_local_witness pair hp hc hGraph
    exact ⟨y,w,Or.inr (Or.inl ((DeltaFormula.realize_unaryRewriteF R 0 1 2 3 4 5
      ![nums 1,x,c,g,y,w]).mp hLocal))⟩
  | @binderNode _ _ body hp _ =>
    intro hChild _
    have hc (z : ℕ) : R z c ↔ z=body :=
      (hChild z).trans (by
        simpa [ne 2 3 (by decide)] using
          (DirectPhysicalChild.at_pair (neg:=nums 1) (binder:=nums 2) (conjunct:=nums 3) (a:=z) hp))
    obtain ⟨y,w,hLocal⟩ := actual_unary_rewrite_local_witness pair hp hc hGraph
    exact ⟨y,w,Or.inr (Or.inr (Or.inl ((DeltaFormula.realize_unaryRewriteF R 0 1 2 3 4 5
      ![nums 2,x,c,g,y,w]).mp hLocal)))⟩
  | @allNode _ _ body hp _ =>
    intro hChild _
    have eq : c=body := by
      apply ext
      intro z
      exact (hChild z).trans (by
        simpa [ne 3 1 (by decide),ne 3 2 (by decide)] using
          (DirectPhysicalChild.at_pair (neg:=nums 1) (binder:=nums 2) (conjunct:=nums 3) (a:=z) hp))
    have input : ModelsSetPair R x (nums 3) c := eq.symm ▸ hp
    obtain ⟨y,w,hLocal⟩ := actual_conjunction_rewrite_local_witness pair sep union input hGraph
    exact ⟨y,w,Or.inr (Or.inr (Or.inr ((DeltaFormula.realize_conjunctionRewriteF R 0 1 2 3 4 5
      ![nums 3,x,c,g,y,w]).mp hLocal)))⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.FixedLowerTypedMarkedKey.native_local_of_atomic_witness
