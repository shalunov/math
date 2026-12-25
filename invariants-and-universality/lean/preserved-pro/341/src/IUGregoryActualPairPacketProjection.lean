import IUGregoryRawInternalUnionStock
import IUGregoryActualDeltaBindPairStock
import IUGregoryActualBoundedStrongCutTransport
import Mathlib.Data.Fin.VecNotation

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- An exact selected-component read of an actual pair pool, by
one bounded separation inside two actual unions. The selector is
a fixed external Boolean choosing one of two finite Δ formulas;
no choice of a function of the raw carrier is assumed. -/
theorem actual_pair_component_projection_of_separation {D : Type u}
    (R : D→D→Prop) (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (pool : D) (chooseFirst : Bool) :
    ∃ image,∀ y,R y image ↔ ∃ evidence,R evidence pool ∧
      ∃ first second,ModelsSetPair R evidence first second ∧
        (if chooseFirst then first else second)=y := by
  obtain ⟨a,ha⟩ := union pool
  obtain ⟨b,hb⟩ := union a
  let read : DeltaFormula 2 :=
    DeltaFormula.bExists 0 (fun up evidence=>
      DeltaFormula.bindActualPair evidence (fun lift first second=>
        .equal (if chooseFirst then first else second) (lift (up 1))))
  have exactRead (y : D) :
      read.realize R (Fin.snoc (![pool] : Fin 1→D) y) ↔
        ∃ evidence,R evidence pool ∧ ∃ first second,
          ModelsSetPair R evidence first second ∧ (if chooseFirst then first else second)=y := by
    let env : Fin 2 → D := Fin.snoc (![pool] : Fin 1→D) y
    have poolRead : env 0=pool := by simp [env]
    have exposed (e : D) :
        (DeltaFormula.bindActualPair (Fin.last 2)
          (fun lift first second=>.equal (if chooseFirst then first else second) (lift (Fin.castSucc (1:Fin 2))))).realize R
          (Fin.snoc env e) ↔
        ∃ first second,ModelsSetPair R e first second ∧ (if chooseFirst then first else second)=y := by
      refine DeltaFormula.realize_bindActualPair_of_exactRead R _ _ _ _ ?_
      intro ss first rr second
      cases chooseFirst <;> simp [DeltaFormula.realize,env]
    change read.realize R env ↔ _
    unfold read
    rw [DeltaFormula.realize_bExists,poolRead]
    simp only [exposed]
  obtain ⟨image,hImage⟩ := sep 1 read ![pool] b
  refine ⟨image,fun y=>(hImage y).trans ?_⟩
  rw [exactRead y]
  constructor
  · exact And.right
  · rintro ⟨e,he,first,second,hPair,hSelected⟩
    have yB : R y b := by
      obtain ⟨singleton,other,hs,ht,hE⟩ := hPair
      cases chooseFirst
      · have e₂ : second=y := by simpa using hSelected
        have inside : R other a := (ha other).mpr ⟨e,he,(hE other).mpr (Or.inr rfl)⟩
        exact (hb y).mpr ⟨other,inside,(ht y).mpr (Or.inr e₂.symm)⟩
      · have e₁ : first=y := by simpa using hSelected
        have inside : R singleton a := (ha singleton).mpr ⟨e,he,(hE singleton).mpr (Or.inl rfl)⟩
        exact (hb y).mpr ⟨singleton,inside,(hs y).mpr e₁.symm⟩
    exact ⟨yB,e,he,first,second,hPair,hSelected⟩

theorem actual_pair_first_projection_of_separation {D : Type u}
    (R : D→D→Prop) (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (pool : D) : ∃ image,∀ y,R y image ↔ ∃ evidence,R evidence pool ∧
      ∃ second,ModelsSetPair R evidence y second := by
  obtain ⟨image,hRead⟩ := actual_pair_component_projection_of_separation R sep union pool true
  refine ⟨image,fun y=>(hRead y).trans ?_⟩
  constructor
  · rintro ⟨e,he,first,second,hPair,h⟩
    have hEq : first=y := by simpa using h
    exact ⟨e,he,second,hEq ▸ hPair⟩
  · rintro ⟨e,he,second,hPair⟩
    exact ⟨e,he,y,second,hPair,by simp⟩

theorem actual_pair_second_projection_of_separation {D : Type u}
    (R : D→D→Prop) (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (pool : D) : ∃ image,∀ y,R y image ↔ ∃ evidence,R evidence pool ∧
      ∃ first,ModelsSetPair R evidence first y := by
  obtain ⟨image,hRead⟩ := actual_pair_component_projection_of_separation R sep union pool false
  refine ⟨image,fun y=>(hRead y).trans ?_⟩
  constructor
  · rintro ⟨e,he,first,second,hPair,h⟩
    have hEq : second=y := by simpa using h
    exact ⟨e,he,first,hEq ▸ hPair⟩
  · rintro ⟨e,he,first,hPair⟩
    exact ⟨e,he,first,y,hPair,by simp⟩

/-- Bounded evidence collection followed by literal pair projection.
One true projected cut has both directions: every row is justified by
an actual source member, and every source member has an evidence
packet whose first component belongs to that same cut. -/
theorem actual_bounded_pair_packet_collection {D : Type u}
    (R : D→D→Prop) (coll : CollectsBoundedOverTuple R)
    (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (n : ℕ) (q : DeltaFormula (n+2)) (params : Fin n→D) (src : D)
    (coverage : ∀ x,R x src→∃ evidence,q.realize R (Fin.append params ![x,evidence]))
    (unpack : ∀ x evidence,q.realize R (Fin.append params ![x,evidence]) →
      ∃ y tail,ModelsSetPair R evidence y tail) :
    ∃ cut,
      (∀ y,R y cut→∃ x evidence tail,R x src ∧
        q.realize R (Fin.append params ![x,evidence]) ∧ ModelsSetPair R evidence y tail) ∧
      ∀ x,R x src→∃ y evidence tail,R y cut ∧
        q.realize R (Fin.append params ![x,evidence]) ∧ ModelsSetPair R evidence y tail := by
  obtain ⟨pool,hCov,hUsed⟩ :=
    collects_strongly_bounded_tuple_of_collection_and_separation R coll sep n q params src coverage
  obtain ⟨cut,hCut⟩ := actual_pair_first_projection_of_separation R sep union pool
  refine ⟨cut,?_,?_⟩
  · intro y hy
    obtain ⟨e,he,tail,hPair⟩ := (hCut y).mp hy
    obtain ⟨x,hx,hq⟩ := hUsed e he
    exact ⟨x,e,tail,hx,hq,hPair⟩
  · intro x hx
    obtain ⟨e,he,hq⟩ := hCov x hx
    obtain ⟨y,tail,hPair⟩ := unpack x e hq
    exact ⟨y,e,tail,(hCut y).mpr ⟨e,he,tail,hPair⟩,hq,hPair⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_pair_first_projection_of_separation
#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_pair_packet_collection
