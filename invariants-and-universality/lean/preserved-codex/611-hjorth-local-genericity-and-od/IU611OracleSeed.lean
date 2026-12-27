import IU611OracleUp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem innerJoin (ht : M.isTrans t) (p : Inner M t a) (q : Inner M t b) :
    Inner M t (join M a b) := unionL ht (pairL p q)
theorem innerAdd (ht : M.isTrans t) (p : Inner M t a) (q : Inner M t b) :
    Inner M t (adjoin M a b) := innerJoin ht q (pairL p p)

theorem tcPair (ka : TC M a p) (kb : TC M b q) :
    TC M (M.pair a b) (adjoin M (M.pair a b) (join M p q)) := by
  refine ⟨adjoinH.mpr (.inr rfl),?_,?_⟩
  · intro i hi j hj
    apply adjoinH.mpr
    left
    apply joinH.mpr
    rcases adjoinH.mp hi with h|rfl
    · exact (joinH.mp h).imp (fun h => ka.2.1 _ h _ hj) (fun h => kb.2.1 _ h _ hj)
    rcases (z.pair_spec ..).mp hj with rfl|rfl
    · exact .inl ka.1
    exact .inr kb.1
  intro c k tr i hi
  rcases adjoinH.mp hi with h|rfl
  · rcases joinH.mp h with h|h
    · exact ka.2.2 _ (tr _ k _ ((z.pair_spec ..).mpr (.inl rfl))) tr _ h
    exact kb.2.2 _ (tr _ k _ ((z.pair_spec ..).mpr (.inr rfl))) tr _ h
  exact k

theorem tcOrdInside (ht : M.isTrans t) (ha : Inner M t a) (o : Ordinals M a) :
    ∃ v, TC M a v ∧ Inner M t v :=
  ⟨_,closureTC o,innerJoin ht (pairL ha ha) (innerJoin ht ha (unionL ht ha))⟩

theorem tcDegInside (ht : M.isTrans t) (ha : Inner M t a)
    (o : Ordinals M (M.sUnion a)) : ∃ v, TC M a v ∧ Inner M t v := by
  let d := M.sUnion a
  let s := join M d (M.sUnion d)
  have sub : M.isTrans s := by
    have low (i) : M.mem i s ↔ Lower M d i := by rw [joinH,z.union_spec d i];rfl
    exact fun i hi j hj => (low j).mpr (lowerSub o ((low i).mp hi) hj)
  have l := unionL ht ha
  refine ⟨_,⟨adjoinH.mpr (.inr rfl),?_,?_⟩,
    innerAdd ht ha (innerJoin ht ha (innerJoin ht l (unionL ht l)))⟩
  · intro i hi j hj
    apply adjoinH.mpr
    left
    apply joinH.mpr
    rcases adjoinH.mp hi with h|rfl
    · rcases joinH.mp h with m|m
      · exact .inr (joinH.mpr (.inl ((z.union_spec ..).mpr ⟨_,m,hj⟩)))
      exact .inr (sub _ m _ hj)
    exact .inl hj
  intro c k tr i hi
  rcases adjoinH.mp hi with h|rfl
  · rcases joinH.mp h with m|m
    · exact tr _ k _ m
    have l (i) (hi : M.mem i d) : M.mem i c := by
      obtain ⟨_,p,q⟩ := (z.union_spec ..).mp hi
      exact tr _ (tr _ k _ p) _ q
    rcases joinH.mp m with m|m
    · exact l _ m
    obtain ⟨_,p,q⟩ := (z.union_spec ..).mp m
    exact tr _ (l _ p) _ q
  exact k

theorem degOrd (a : Tape M) : Ordinals M (M.sUnion (IU823FO.degree a)) := by
  intro i hi
  obtain ⟨_,m,p⟩ := (z.union_spec ..).mp hi
  obtain ⟨b,rfl,_⟩ := (IU823FO.degree_spec a _).mp m
  exact natOrdinal (b.sub _ p)

theorem embedInner (ht : M.isTrans t) (ha : Inner M t a)
    (h : Inner M a x) : Inner M t x := by
  let N := model ht
  haveI : ZF N := modelZF ht
  let j := inc ht
  obtain ⟨i,b,p,m⟩ := h
  let I : N.obj := ⟨i,innerOrdinal ht p.1⟩
  obtain ⟨v,k⟩ := levelExists (M:=N) ⟨a,ha⟩ ((innerOrdinalIff ht I).mp p.1)
  have e : b = j.up v := p.unique (levelAgreement (transparentInc ht) k)
  exact Inner.down (show Inner M t (j.up v) from v.property) ht (e ▸ m)

theorem embedSeed (ht : M.isTrans t) (hu : Inner M t u) (hv : Inner M t v)
    (ou : Ordinals M u) (kt : ∃ w, TC M v w ∧ Inner M t w) (s : Seed M u v a) :
    Inner M t a := by
  obtain ⟨_,k,h⟩ := tcOrdInside ht hu ou
  obtain ⟨_,l,g⟩ := kt
  have eq := tcUnique s (tcPair k l)
  rw [eq]
  exact innerAdd ht (pairL hu hv) (innerJoin ht h g)

end IU611.Hjorth
