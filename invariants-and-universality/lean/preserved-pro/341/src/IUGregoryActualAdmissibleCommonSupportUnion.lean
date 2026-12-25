import IUGregoryRawInternalUnionStock
import IUGregoryActualPairPacketProjection
import IUGregoryActualOriginalIndexedTheoryData

open Set Function
open scoped Classical
universe supportD

namespace InvariantsUniversality.GregoryFragment

/-- Collect a genuine bounded derivation packet for each chosen
consequence row, project its first component (the set of tagged input
rows used in that derivation), and take one actual union. This union
does not index output cuts separately by the slices or by the proofs.
The bounded program may choose different proofs for a row. -/
theorem actual_bounded_pair_packet_support_union
    {D : Type supportD} (R : D→D→Prop) (coll : CollectsBoundedOverTuple R)
    (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (n : ℕ) (q : DeltaFormula (n+2)) (params : Fin n→D) (src : D)
    (coverage : ∀ x,R x src→∃ evidence,q.realize R (Fin.append params ![x,evidence]))
    (unpack : ∀ x evidence,q.realize R (Fin.append params ![x,evidence]) →
      ∃ used proof,ModelsSetPair R evidence used proof) :
    ∃ common,
      (∀ z,R z common→∃ x evidence used proof,R x src ∧
        q.realize R (Fin.append params ![x,evidence]) ∧
        ModelsSetPair R evidence used proof ∧ R z used) ∧
      ∀ x,R x src→∃ evidence used proof,
        q.realize R (Fin.append params ![x,evidence]) ∧
        ModelsSetPair R evidence used proof ∧ ∀ z,R z used→R z common := by
  obtain ⟨pool,source,all⟩ :=
    actual_bounded_pair_packet_collection R coll sep union n q params src coverage unpack
  obtain ⟨common,hCommon⟩ := union pool
  refine ⟨common,?_,?_⟩
  · intro z hz
    obtain ⟨used,hUsed,hzUsed⟩ := (hCommon z).mp hz
    obtain ⟨x,evidence,proof,hx,checked,hPair⟩ := source used hUsed
    exact ⟨x,evidence,used,proof,hx,checked,hPair,hzUsed⟩
  · intro x hx
    obtain ⟨used,evidence,proof,hUsed,checked,hPair⟩ := all x hx
    exact ⟨evidence,used,proof,checked,hPair,fun z hz=>(hCommon z).mpr ⟨used,hUsed,hz⟩⟩

/-- Preserve the literal pointed index and source formula in the union.
No choice of a separate cut for each index is implicit in this theorem:
both coverage and absence of junk refer to this one physical set. -/
theorem actual_bounded_pair_packet_tagged_support_union
    {D : Type supportD} (R : D→D→Prop) (coll : CollectsBoundedOverTuple R)
    (sep : SeparatesBoundedPredicates R) (union : HasInternalUnion R)
    (n : ℕ) (q : DeltaFormula (n+2)) (params : Fin n→D) (src J : D)
    (types : D→Set D)
    (coverage : ∀ x,R x src→∃ evidence,q.realize R (Fin.append params ![x,evidence]))
    (unpack : ∀ x evidence,q.realize R (Fin.append params ![x,evidence]) →
      ∃ used proof,ModelsSetPair R evidence used proof)
    (tagged : ∀ x evidence used proof,R x src →
      q.realize R (Fin.append params ![x,evidence]) →
      ModelsSetPair R evidence used proof → RawTaggedTypeCut R J types used) :
    ∃ common,RawTaggedTypeCut R J types common ∧
      ∀ x,R x src→∃ evidence used proof,
        q.realize R (Fin.append params ![x,evidence]) ∧
        ModelsSetPair R evidence used proof ∧ ∀ z,R z used→R z common := by
  obtain ⟨common,source,all⟩ :=
    actual_bounded_pair_packet_support_union R coll sep union n q params src coverage unpack
  refine ⟨common,?_,all⟩
  intro z hz
  obtain ⟨x,evidence,used,proof,hx,checked,hPair,hzUsed⟩ := source z hz
  exact tagged x evidence used proof hx checked hPair z hzUsed

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_pair_packet_support_union
#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_pair_packet_tagged_support_union
