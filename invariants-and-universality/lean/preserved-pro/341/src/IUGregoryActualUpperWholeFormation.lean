import IUGregoryActualUpperLocalInstruction
import IUGregoryActualDirectFalseTapeTypedAccessibility

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def ActualUpperTypedKey (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank) (key : ℕ) : Prop :=
  ∃ width root,ModelsSetPair (rawMem E) key root (nums width) ∧
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) width 0 root ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) width (root+4)

structure ActualUpperWork (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (omega key domain : ℕ) : Prop where
  smaller : ∀ k,rawMem E k domain→
    FreshPhysicalKeyChild (rawMem E) (nums 1) (nums 2) (nums 3) k key ∧ ActualUpperTypedKey E nums B k
  step : ∀ graph,RawRunGraphOn (rawMem E) domain graph→∃ out cert,
    RawUpperKeyLocalInstruction (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3)
      (nums 4) key domain graph out cert

namespace ActualUpperTypedKey

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
variable (ins : HasInternalInsert (rawMem E))
variable (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
variable (union : HasInternalUnion (rawMem E))

include H ext parser pair ins coll sep union in
theorem actual_work {key : ℕ} (good : ActualUpperTypedKey E nums B key) :
    ∃ domain,ActualUpperWork E nums B omega key domain := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  have singleton (k : ℕ) : ∃ domain,∀ x,R x domain ↔ x=k := by
    obtain ⟨domain,hD⟩ := ins k (nums 0)
    exact ⟨domain,fun x=>by unfold R; rw [hD x]; exact ⟨fun h=>h.elim id (fun e=>(empty x e).elim),Or.inl⟩⟩
  obtain ⟨n,root,kp,typed,mk⟩ := good
  cases typed with
  | @atomNode _ root k label args old =>
    have named := mk.root ((parser.2 n root).1 k label args old)
    refine ⟨nums 0,⟨fun x hx=>(empty x hx).elim,?_⟩⟩
    intro graph _
    rcases named with ⟨i,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨out,cert,run⟩ := H.actual_upper_ordinary_atom_witness_exists ext pair ins old
      exact ⟨out,cert,root,nums n,kp,Or.inl ⟨empty,Or.inr run⟩⟩
    · obtain ⟨g,hFrame,_⟩ := old
      exact ⟨root,g,root,nums n,kp,Or.inl ⟨empty,Or.inl ⟨rfl,hFrame⟩⟩⟩
  | @negNode _ root child hp childTyped =>
    have head := (parser.2 n root).2.1 child hp
    have childMark := mk.below (m:=n) (j:=child+4) (by simp only [RawBank.Depends,head])
    obtain ⟨entry,hEntry⟩ := pair child (nums n)
    obtain ⟨domain,hDomain⟩ := singleton entry
    refine ⟨domain,⟨?_,?_⟩⟩
    · intro k hk
      have e : k=entry := (hDomain k).mp hk
      exact ⟨⟨root,nums n,child,nums n,kp,e.symm ▸ hEntry,Or.inl ⟨hp,rfl⟩⟩,
        ⟨n,child,e.symm ▸ hEntry,childTyped,childMark⟩⟩
    · intro graph over
      obtain ⟨b,hB⟩ := over.2 entry ((hDomain _).mpr rfl)
      obtain ⟨out,hOut⟩ := pair (nums 1) b
      exact ⟨out,entry,root,nums n,kp,Or.inr (Or.inl
        ⟨child,nums n,b,hp,hEntry,hDomain,rfl,hB,hOut⟩)⟩
  | @binderNode _ root child hp childTyped =>
    have head := (parser.2 n root).2.2.1 child hp
    have childMark := mk.below (m:=n+1) (j:=child+4) (by simp only [RawBank.Depends,head])
    have typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 child :=
      childTyped.rebase_total_width rfl
    obtain ⟨entry,hEntry⟩ := pair child (nums (n+1))
    obtain ⟨domain,hDomain⟩ := singleton entry
    refine ⟨domain,⟨?_,?_⟩⟩
    · intro k hk
      have e : k=entry := (hDomain k).mp hk
      exact ⟨⟨root,nums n,child,nums (n+1),kp,e.symm ▸ hEntry,Or.inr (Or.inl ⟨hp,H.2.1 n⟩)⟩,
        ⟨n+1,child,e.symm ▸ hEntry,typed,childMark⟩⟩
    · intro graph over
      obtain ⟨b,hB⟩ := over.2 entry ((hDomain _).mpr rfl)
      obtain ⟨out,hOut⟩ := pair (nums 2) b
      exact ⟨out,entry,root,nums n,kp,Or.inr (Or.inr (Or.inl
        ⟨child,nums (n+1),b,hp,hEntry,hDomain,⟨(H.2.2 _).mpr ⟨n+1,rfl⟩,H.2.1 n⟩,hB,hOut⟩))⟩
  | @allNode _ root roster hp children =>
    obtain ⟨head,childIndex⟩ := (parser.2 n root).2.2.2.1 roster hp
    have childMark (a : ℕ) (ha : R a roster) :
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (a+4) := by
      apply mk.below
      simp only [RawBank.Depends,head]
      exact ⟨a,by simp [childIndex a,show rawMem E a roster from ha]⟩
    obtain ⟨domain,hDomain⟩ := actual_pair_fixed_second_image R ext pair coll sep roster (nums n)
    have ready (a : ℕ) (ha : R a roster) : ∃ k,R k domain ∧ ModelsSetPair R k a (nums n) := by
      obtain ⟨k,hK⟩ := pair a (nums n)
      exact ⟨k,(hDomain k).mpr ⟨a,ha,hK⟩,hK⟩
    refine ⟨domain,⟨?_,?_⟩⟩
    · intro k hk
      obtain ⟨a,ha,hC⟩ := (hDomain k).mp hk
      exact ⟨⟨root,nums n,a,nums n,kp,hC,Or.inr (Or.inr ⟨roster,hp,ha,rfl⟩)⟩,
        ⟨n,a,hC,children a ha,childMark a ha⟩⟩
    · intro graph over
      obtain ⟨img,hImg⟩ := actual_pair_second_projection_of_separation R sep union graph
      have image (y : ℕ) : R y img ↔ ∃ k,RawRunValue R graph k y := by
        exact (hImg y).trans ⟨fun ⟨r,hr,k,hK⟩=>⟨k,r,hr,hK⟩,fun ⟨k,r,hr,hK⟩=>⟨r,hr,k,hK⟩⟩
      obtain ⟨out,hOut⟩ := pair (nums 3) img
      exact ⟨out,img,root,nums n,kp,Or.inr (Or.inr (Or.inr
        ⟨roster,hp,⟨fun k=>(hDomain k).mp,ready⟩,RawRunImage.of_exact over image,hOut⟩))⟩

theorem fresh_key_accessible_of_physical_child {D : Type u} {R : D→D→Prop}
    (neg binder all : D) {root : D} (ac : Acc (DirectPhysicalChild R neg binder all) root) :
    ∀ key width,ModelsSetPair R key root width→Acc (FreshPhysicalKeyChild R neg binder all) key := by
  induction ac with
  | intro p _ next =>
    intro key width h
    refine Acc.intro key ?_
    intro key' edge
    obtain ⟨a,w,hK,hEdge⟩ := (FreshPhysicalKeyChild.at_parent h).mp edge
    exact next a hEdge.to_direct key' w hK

include H ext parser pair ins coll sep union in
theorem actual_exists {key root n : ℕ} (wf : WellFounded B.Depends)
    (loc : ModelsSetPair (rawMem E) key root (nums n))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4)) :
    ∃ out cert bank rows,ModelsSetPair (rawMem E) cert bank rows ∧
      RawRunChart (rawMem E) DeltaFormula.actualUpperRewriteInstructionF omega bank rows ∧
      RawRunValue (rawMem E) rows key out := by
  let R := rawMem E
  let q := DeltaFormula.actualUpperRewriteInstructionF
  let down := FreshPhysicalKeyChild R (nums 1) (nums 2) (nums 3)
  have access : Acc down key := fresh_key_accessible_of_physical_child (nums 1) (nums 2) (nums 3)
    (RawBank.typed_physical_formula_child_accessible H parser wf typed) key (nums n) loc
  refine actual_bounded_run_exists_of_local_child_shape R coll sep union ins pair q omega down
    (ActualUpperTypedKey E nums B) (ActualUpperWork E nums B omega)
    (fun _ _ good=>actual_work H ext parser pair ins coll sep union good)
    (fun _ _ k _ work hk=>work.smaller k hk) ?_ access ⟨n,root,loc,typed,mark⟩
  intro x _ _ c work bank rows graph _ cover _
  obtain ⟨out,cert,h⟩ := work.step graph cover
  exact ⟨out,cert,(DeltaFormula.realize_actualUpperRewriteInstructionF H ext x c graph out cert).mpr h⟩

end ActualUpperTypedKey
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualUpperTypedKey.actual_exists
