import IUGregoryActualDirectPhysicalChildSets
import IUGregoryActualRawPairRowExtensionality
import IUGregoryActualPairPacketProjection
import IUGregoryActualAtomFreshSlotCertified
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- A fresh-slot transform must remember the opened depth, because
the same physical syntax address can be reused under different
binder depths. In particular a raw address alone is not its key. -/
def RawFreshLocatedEdge {D : Type u} (R : D→D→Prop)
    (neg binder all root depth child childDepth : D) : Prop :=
  (ModelsSetPair R root neg child ∧ childDepth=depth) ∨
  (ModelsSetPair R root binder child ∧ (∀ z,R z childDepth ↔ R z depth ∨ z=depth)) ∨
  ∃ ch,ModelsSetPair R root all ch ∧ R child ch ∧ childDepth=depth

def FreshPhysicalKeyChild {D : Type u} (R : D→D→Prop)
    (neg binder all childKey parentKey : D) : Prop :=
  ∃ root depth child childDepth,ModelsSetPair R parentKey root depth ∧
    ModelsSetPair R childKey child childDepth ∧ RawFreshLocatedEdge R neg binder all root depth child childDepth

theorem FreshPhysicalKeyChild.at_parent {D : Type u} {R : D→D→Prop}
    {neg binder all parentKey root depth childKey : D}
    (located : ModelsSetPair R parentKey root depth) :
    FreshPhysicalKeyChild R neg binder all childKey parentKey ↔
      ∃ child childDepth,ModelsSetPair R childKey child childDepth ∧
        RawFreshLocatedEdge R neg binder all root depth child childDepth := by
  constructor
  · rintro ⟨root',depth',child,childDepth,hP,hC,h⟩
    obtain ⟨rfl,rfl⟩ := located.components_unique hP
    exact ⟨child,childDepth,hC,h⟩
  · rintro ⟨child,childDepth,hC,h⟩
    exact ⟨root,depth,child,childDepth,located,hC,h⟩

theorem RawFreshLocatedEdge.at_pair {D : Type u} {R : D→D→Prop}
    {neg binder all tag body root depth child childDepth : D}
    (h : ModelsSetPair R root tag body) :
    RawFreshLocatedEdge R neg binder all root depth child childDepth ↔
      (tag=neg ∧ child=body ∧ childDepth=depth) ∨
      (tag=binder ∧ child=body ∧ (∀ z,R z childDepth ↔ R z depth ∨ z=depth)) ∨
      (tag=all ∧ R child body ∧ childDepth=depth) := by
  constructor
  · rintro (⟨hp,hd⟩|⟨hp,hd⟩|⟨set,hp,ha,hd⟩)
    · obtain ⟨et,ec⟩ := h.components_unique hp
      exact Or.inl ⟨et,ec.symm,hd⟩
    · obtain ⟨et,ec⟩ := h.components_unique hp
      exact Or.inr (Or.inl ⟨et,ec.symm,hd⟩)
    · obtain ⟨et,ec⟩ := h.components_unique hp
      exact Or.inr (Or.inr ⟨et,ec.symm ▸ ha,hd⟩)
  · rintro (⟨et,ec,hd⟩|⟨et,ec,hd⟩|⟨et,ha,hd⟩)
    · exact Or.inl ⟨et ▸ ec.symm ▸ h,hd⟩
    · exact Or.inr (Or.inl ⟨et ▸ ec.symm ▸ h,hd⟩)
    · exact Or.inr (Or.inr ⟨body,et ▸ h,ha,hd⟩)

theorem RawFreshLocatedEdge.to_direct {D : Type u} {R : D→D→Prop}
    {neg binder all root depth child childDepth : D}
    (h : RawFreshLocatedEdge R neg binder all root depth child childDepth) :
    DirectPhysicalChild R neg binder all child root := by
  rcases h with ⟨hp,_⟩|⟨hp,_⟩|⟨set,hp,ha,_⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr ⟨set,hp,ha⟩)

theorem freshPhysicalKeyChild_acc_of_raw_acc {D : Type u} {R : D→D→Prop}
    {neg binder all root : D} (h : Acc R root) :
    ∀ key depth,ModelsSetPair R key root depth→Acc (FreshPhysicalKeyChild R neg binder all) key := by
  have acc := directPhysicalChild_acc_of_raw_acc neg binder all h
  clear h
  induction acc with
  | intro node _ below =>
    intro key depth hP
    refine Acc.intro key ?_
    intro childKey step
    obtain ⟨a,d,hC,here⟩ := (FreshPhysicalKeyChild.at_parent hP).mp step
    exact below a here.to_direct childKey d hC

/-- The actual set of pairs from a true raw source set with one
fixed second coordinate. Bounded strong collection forms it;
raw extensionality, not a choice of ordering, makes its coverage
independent of any representative of an ordered pair. -/
theorem actual_pair_fixed_second_image {D : Type u} (R : D→D→Prop)
    (ext : ∀ a b,(∀ z,R z a ↔ R z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (src second : D) :
    ∃ image,∀ p,R p image ↔ ∃ x,R x src ∧ ModelsSetPair R p x second := by
  let q : DeltaFormula 3 := DeltaFormula.actualPair 2 1 0
  have read (x p : D) : q.realize R (Fin.append (![second] : Fin 1→D) ![x,p]) ↔
      ModelsSetPair R p x second := by
    have environment : Fin.append (![second] : Fin 1→D) ![x,p] = ![second,x,p] := by
      funext i
      fin_cases i <;> rfl
    rw [environment]
    exact DeltaFormula.realize_actualPair R 2 1 0 ![second,x,p]
  have enough (x : D) (_ : R x src) :
      ∃ p,q.realize R (Fin.append (![second] : Fin 1→D) ![x,p]) := by
    obtain ⟨p,hp⟩ := pair x second
    exact ⟨p,(read x p).mpr hp⟩
  obtain ⟨image,covered,only⟩ := collects_strongly_bounded_tuple_of_collection_and_separation
    R coll sep 1 q ![second] src enough
  refine ⟨image,fun p=>?_⟩
  constructor
  · intro hp
    obtain ⟨x,hx,hQ⟩ := only p hp
    exact ⟨x,hx,(read x p).mp hQ⟩
  · rintro ⟨x,hx,hP⟩
    obtain ⟨p',hp',hQ⟩ := covered x hx
    have e := hP.gammaPrefix_same_row ext ((read x p').mp hQ)
    exact e.symm ▸ hp'

/-- Each physically typed parent key has an actual set of all of
its exact depth-sensitive child keys. For a genuine conjunction
one bounded collection handles the whole (arbitrarily large
actual countable) child roster at the old depth. -/
theorem OmegaStandard.actual_fresh_physical_key_childSet
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega base d root key : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (ins : HasInternalInsert (rawMem E))
    (hKey : ModelsSetPair (rawMem E) key root (nums d))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d root) :
    ∃ children,∀ a,rawMem E a children ↔
      FreshPhysicalKeyChild (rawMem E) (nums 1) (nums 2) (nums 3) a key := by
  let R := rawMem E
  have empty (a : ℕ) : ¬rawMem E a (nums 0) := fun ha=>Bool.false_ne_true ((H.1 a).symm.trans ha)
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  revert hKey
  cases typed with
  | atomNode stamp =>
    intro hKey
    obtain ⟨g,⟨front,data,hX,_,_⟩,_⟩ := stamp
    refine ⟨nums 0,fun a=>?_⟩
    rw [FreshPhysicalKeyChild.at_parent hKey]
    simp [empty a,RawFreshLocatedEdge.at_pair hX,ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)]
  | @negNode d root child hX _ =>
    intro hKey
    obtain ⟨entry,hEntry⟩ := pair child (nums d)
    obtain ⟨children,childMem⟩ := ins entry (nums 0)
    refine ⟨children,fun a=>?_⟩
    rw [childMem,FreshPhysicalKeyChild.at_parent hKey]
    simp only [empty,or_false,RawFreshLocatedEdge.at_pair hX,ne 1 2 (by decide),ne 1 3 (by decide),
      eq_self_iff_true,true_and,false_and,or_false]
    constructor
    · intro e
      exact ⟨child,nums d,e.symm ▸ hEntry,rfl,rfl⟩
    · rintro ⟨b,e,hB,rfl,rfl⟩
      exact hB.gammaPrefix_same_row ext hEntry
  | @binderNode d root child hX _ =>
    intro hKey
    obtain ⟨entry,hEntry⟩ := pair child (nums (d+1))
    obtain ⟨children,childMem⟩ := ins entry (nums 0)
    refine ⟨children,fun a=>?_⟩
    rw [childMem,FreshPhysicalKeyChild.at_parent hKey]
    simp only [empty,or_false,RawFreshLocatedEdge.at_pair hX,ne 2 1 (by decide),ne 2 3 (by decide),
      eq_self_iff_true,true_and,false_and,false_or,or_false]
    constructor
    · intro e
      exact ⟨child,nums (d+1),e.symm ▸ hEntry,rfl,H.2.1 d⟩
    · rintro ⟨b,e,hB,rfl,hE⟩
      have e' : e=nums (d+1) := ext _ _ (fun z=>(hE z).trans (H.2.1 d z).symm)
      exact (e' ▸ hB).gammaPrefix_same_row ext hEntry
  | @allNode d root ch hX _ =>
    intro hKey
    obtain ⟨children,childMem⟩ := actual_pair_fixed_second_image (rawMem E) ext pair coll sep ch (nums d)
    refine ⟨children,fun a=>?_⟩
    rw [childMem,FreshPhysicalKeyChild.at_parent hKey]
    simp only [RawFreshLocatedEdge.at_pair hX,ne 3 1 (by decide),ne 3 2 (by decide),
      eq_self_iff_true,true_and,false_and,false_or]
    constructor
    · rintro ⟨b,hb,hB⟩
      exact ⟨b,nums d,hB,hb,rfl⟩
    · rintro ⟨b,e,hB,hb,rfl⟩
      exact ⟨b,hb,hB⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_pair_fixed_second_image
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_fresh_physical_key_childSet
