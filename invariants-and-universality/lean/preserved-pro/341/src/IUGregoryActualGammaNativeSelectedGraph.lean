import IUGregoryActualGammaSelectedNumeral
import IUGregoryNativeRawCollectionStock
import IUGregoryRawInternalUnionStock
import Mathlib.Data.Fin.VecNotation

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gammaBinaryUnionD

/-- Actual binary union from the given pair and union operations. -/
theorem gammaNative_binaryUnion {D : Type gammaBinaryUnionD} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (union : HasInternalUnion R) (a b : D) :
    ∃ c,∀ x,R x c↔R x a∨R x b := by
  obtain ⟨p,s,t,hs,ht,hp⟩ := pair a b
  obtain ⟨v,hv⟩ := union p
  obtain ⟨c,hc⟩ := union v
  have elements (y : D) : R y v↔y=a∨y=b := by
    constructor
    · rintro h
      obtain ⟨q,hq,z⟩ := (hv y).mp h
      rcases (hp q).mp hq with rfl|rfl
      · exact Or.inl ((hs _).mp z)
      · exact (ht _).mp z
    · rintro (rfl|rfl)
      · exact (hv _).mpr ⟨s,(hp _).mpr (Or.inl rfl),(hs _).mpr rfl⟩
      · exact (hv _).mpr ⟨t,(hp _).mpr (Or.inr rfl),(ht _).mpr (Or.inr rfl)⟩
  refine ⟨c,fun x=>(hc x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases (elements y).mp hy with rfl|rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (ha|hb)
    · exact ⟨a,(elements _).mpr (Or.inl rfl),ha⟩
    · exact ⟨b,(elements _).mpr (Or.inr rfl),hb⟩

/-- A Δ separation of the union of the actual fixed/yes/no row
rosters. No ordinal-rank test, Cartesian product set, replacement,
global search, or externally computed completed address graph
is required. The entire output lies in the same well-founded part. -/
theorem OmegaStandard.actual_literalGammaAddressGraph_in_WFPart
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    (omega bank fixed pick yes no : WFPart (rawMem E))
    (H : OmegaStandard E nums omega.val)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (union : HasInternalUnion (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (T : ℕ→LiteralGammaAddressCommand) (F : Set ForbiddenCylinder)
    (P : ExactGammaNumeralAddressParameters (rawMem E) nums e onto T F
      bank.val fixed.val pick.val yes.val no.val) :
    ∃ out : WFPart (rawMem E),
      ModelsIndexGraph (rawMem E) nums (fun i=>nums ((T i).eval F)) out.val := by
  obtain ⟨changeable,hc⟩ := gammaNative_binaryUnion pair union yes.val no.val
  obtain ⟨pool,hp⟩ := gammaNative_binaryUnion pair union fixed.val changeable
  let p : Fin 6→ℕ := ![omega.val,bank.val,fixed.val,pick.val,yes.val,no.val]
  let q : DeltaFormula 7 := DeltaFormula.gammaActualSelectRow 0 1 2 3 4 5 6
  obtain ⟨out,ho⟩ := sep 6 q p pool
  let selected (i d : ℕ) : Prop :=
    RawRunValue (rawMem E) fixed.val i d ∨
      ((∃ k,rawMem E k omega.val ∧ RawRunValue (rawMem E) pick.val i k ∧ rawMem E k bank.val) ∧
        RawRunValue (rawMem E) yes.val i d) ∨
      ((¬∃ k,rawMem E k omega.val ∧ RawRunValue (rawMem E) pick.val i k ∧ rawMem E k bank.val) ∧
        RawRunValue (rawMem E) no.val i d)
  have spec (r : ℕ) : rawMem E r out ↔ rawMem E r pool ∧
      (∃ i,rawMem E i omega.val ∧ ∃ d,rawMem E d omega.val ∧
        ModelsSetPair (rawMem E) r i d ∧ selected i d) := by
    refine (ho r).trans (and_congr Iff.rfl ?_)
    exact DeltaFormula.realize_gammaActualSelectRow (rawMem E) (Fin.snoc p r) 0 1 2 3 4 5 6
  have numerals (i d : ℕ) :
      selected (nums i) (nums d) ↔ (T i).eval F=d := P.selected_iff H pair i d
  have all (r : ℕ) : rawMem E r out ↔
      ∃ i,ModelsSetPair (rawMem E) r (nums i) (nums ((T i).eval F)) := by
    constructor
    · intro h
      obtain ⟨_,i,hi,d,hd,pr,choose⟩ := (spec r).mp h
      obtain ⟨j,rfl⟩ := (H.2.2 i).mp hi
      obtain ⟨k,rfl⟩ := (H.2.2 d).mp hd
      have eq := (numerals j k).mp choose
      exact ⟨j,eq.symm ▸ pr⟩
    · rintro ⟨i,pr⟩
      let d := (T i).eval F
      have choice : selected (nums i) (nums d) := (numerals i d).mpr rfl
      have inPool : rawMem E r pool := by
        rcases choice with f | ⟨_hit,y⟩ | ⟨_miss,n⟩
        · have h := (P.fixedExact.rawRead H.nat_injective pair i d).mp f
          exact (hp r).mpr (Or.inl ((P.fixedExact r).mpr ⟨i,d,h,pr⟩))
        · have h := (P.yesExact.rawRead H.nat_injective pair i d).mp y
          exact (hp r).mpr (Or.inr ((hc r).mpr (Or.inl ((P.yesExact r).mpr ⟨i,d,h,pr⟩))))
        · have h := (P.noExact.rawRead H.nat_injective pair i d).mp n
          exact (hp r).mpr (Or.inr ((hc r).mpr (Or.inr ((P.noExact r).mpr ⟨i,d,h,pr⟩))))
      exact (spec r).mpr ⟨inPool,nums i,(H.2.2 _).mpr ⟨i,rfl⟩,
        nums d,(H.2.2 _).mpr ⟨d,rfl⟩,pr,choice⟩
  have wf : Acc (rawMem E) out := by
    refine .intro _ ?_
    intro r hr
    rcases (hp r).mp ((spec r).mp hr).1 with hf|hother
    · exact fixed.property.inv hf
    · rcases (hc r).mp hother with hy|hn
      · exact yes.property.inv hy
      · exact no.property.inv hn
  refine ⟨⟨out,wf⟩,?_,fun r hr=>(all r).mp hr⟩
  intro i
  obtain ⟨r,hr⟩ := pair (nums i) (nums ((T i).eval F))
  exact ⟨r,(all r).mpr ⟨i,hr⟩,hr⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_literalGammaAddressGraph_in_WFPart
