import SharpMarkedGreatest
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

theorem sharp_greatest_internal_insert
    {B R K p a b : V.obj} (kc : sharpLiteralConstructible V B K)
    (ks : V.sub K R) (kh : Certificate O K)
    (maxi : ∀ C, sharpLiteralConstructible V B C → V.sub C R → Certificate O C → V.sub C K)
    (pc : sharpLiteralConstructible V B p) (ac : sharpLiteralConstructible V B a)
    (bc : sharpLiteralConstructible V B b) (pOK : O.valid p)
    (row : V.atPair R p (V.ordered a b))
    (ab : IU11121.Forcing.Forward O (Triples O K) p a b)
    (ba : IU11121.Forcing.Forward O (Triples O K) p b a) :
    Triples O K p a b := by
  let t := V.ordered p (V.ordered a b)
  let D := V.sUnion (V.pair K (V.singleton t))
  have tc := sharp_marked_ordered pc (sharp_marked_ordered ac bc)
  have dc : sharpLiteralConstructible V B D := sharp_marked_insert kc tc
  have rd (z : V.obj) : V.mem z D ↔ V.mem z K ∨ z = t := by
    rw [V.laws.union_spec]
    refine ⟨fun ⟨u,hu,zu⟩ => ?_,fun h => ?_⟩
    rcases (V.laws.pair_spec _ _ _).mp hu with e|e
    · exact .inl (e ▸ zu)
    · have hz : V.mem z (V.singleton t) := e ▸ zu
      exact .inr (((V.laws.pair_spec t t z).mp hz).elim id id)
    rcases h with h|rfl
    · exact ⟨K,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨V.singleton t,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
        (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have ds : V.sub D R := fun z hz => ((rd z).mp hz).elim (ks _) (fun e => e.symm ▸ row)
  have lift (i x y : V.obj) (f : IU11121.Forcing.Forward O (Triples O K) i x y) :
      IU11121.Forcing.Forward O (Triples O D) i x y := by
    intro q u rq eu
    obtain ⟨r,v,rr,ev,z⟩ := f q u rq eu
    exact ⟨r,v,rr,ev,z.1,(rd _).mpr (.inl z.2)⟩
  have dh : Certificate O D := by
    intro i x y h
    rcases (rd _).mp h.2 with old|new
    · exact ⟨lift _ _ _ (kh i x y ⟨h.1,old⟩).1,lift _ _ _ (kh i x y ⟨h.1,old⟩).2⟩
    · obtain ⟨rfl,e⟩ := ordered_inj (M := V) new
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨lift _ _ _ ab,lift _ _ _ ba⟩
  exact ⟨pOK,maxi D dc ds dh _ ((rd t).mpr (.inr rfl))⟩

end IU13B2.Dyadic.InternalTree.Loom
