import IU13BNativeRule6TailPermutation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Neeman §3.9 in the original token orientation: the new token u
exceeds the old token w. Real reads the actual realization table,
with rank and finite argument tuple paired. No subtype test or
equal-arity assumption is used. -/
def NativeActualRankExceeds (V : ZFCModel.{0})
    (Arity Domain Rank Real u w : V.obj) : Prop :=
  ∃ q p τ κ ν η Low args oldArgs newArgs perm,
    V.atPair Arity u q ∧ V.atPair Arity w p ∧ V.sub p q ∧
    V.atPair Domain u τ ∧ V.atPair Domain w κ ∧ V.mem κ τ ∧
    V.Ordinal ν ∧ V.Ordinal η ∧ (∃ j, j = V.succ ν ∧ V.mem j η) ∧ V.atPair Rank ν Low ∧
    V.Map args q Low ∧ V.Map oldArgs p Low ∧ V.Map newArgs q Low ∧
    V.Map perm q q ∧
    (∀ i j x, V.mem i q → V.mem j q → V.atPair perm i x → V.atPair perm j x → i = j) ∧
    (∀ x, V.mem x q → ∃ i, V.mem i q ∧ V.atPair perm i x) ∧
    (∀ i, V.mem i p → ∃ x, V.atPair oldArgs i x ∧ V.atPair args i x) ∧
    (∀ i, V.mem i q → ∃ j x, V.atPair perm i j ∧
      V.atPair newArgs i x ∧ V.atPair args j x) ∧
    (∃ r, r = V.ordered η oldArgs ∧ V.atPair Real w r) ∧
    (∃ r, r = V.ordered ν newArgs ∧ V.atPair Real u r)

/-- Internally construct the actual Exceeds relation when its genuine
rank and realization tables have been provided. -/
theorem native_actual_rank_exceeds_graph (V : ZFCModel.{0})
    (U W Arity Domain Rank Real : V.obj) :
    ∃ E, V.Rel U W E (NativeActualRankExceeds V Arity Domain Rank Real) := by
  obtain ⟨E,e⟩ := V.relate U W (push Arity (push Domain (push Rank (V.env Real))))
    (fun s => NativeActualRankExceeds V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold NativeActualRankExceeds Sets.Ordinal Sets.isTrans; sets16410)
  exact ⟨E,e⟩

/-- Claim 6.5 uses this actual arrangement. The old final ordinal is
still at n; the new argument is inserted at n and the same ordinal
is at successor n. The internally coded tail permutation relocates
both precisely, while all old earlier arguments are unchanged. -/
theorem native_rule6_successor_arity_exceeds
    {U W Arity Domain Rank Real E u w n κ τ ν η Low oldArgs newArgs : V.obj}
    (ext : V.Rel U W E (NativeActualRankExceeds V Arity Domain Rank Real))
    (uu : V.mem u U) (ww : V.mem w W)
    (uA : V.atPair Arity u (V.succ (V.succ n))) (wA : V.atPair Arity w (V.succ n))
    (uD : V.atPair Domain u τ) (wD : V.atPair Domain w κ) (lt : V.mem κ τ)
    (on : V.Ordinal ν) (oe : V.Ordinal η) (rankGap : V.mem (V.succ ν) η)
    (rank : V.atPair Rank ν Low)
    (old : V.Map oldArgs (V.succ n) Low)
    (new : V.Map newArgs (V.succ (V.succ n)) Low)
    (prior : ∀ i, V.mem i n → V.app oldArgs i = V.app newArgs i)
    (sameLast : V.app oldArgs n = V.app newArgs (V.succ n))
    (oldTruth : V.atPair Real w (V.ordered η oldArgs))
    (newTruth : V.atPair Real u (V.ordered ν newArgs)) :
    V.atPair E u w := by
  obtain ⟨p,pm,pi,po,pn,pa,prefixP⟩ := native_rule6_tail_permutation (V := V) n
  let q := V.succ (V.succ n)
  obtain ⟨base,rel⟩ := V.relate q Low (push p (V.env newArgs))
    (fun s => ∃ j, V.atPair (s 2) (s 0) j ∧ V.atPair (s 3) j (s 1)) (by sets16410)
  change V.Rel q Low base (fun i x => ∃ j, V.atPair p i j ∧ V.atPair newArgs j x) at rel
  obtain ⟨bm,_⟩ := rel.map (by
    intro i hi
    have j := pm.2 _ hi
    have x := new.2 _ j.1
    exact ⟨_,x.1,⟨_,j.2,x.2⟩,fun _ _ ⟨_,hj,hx⟩ =>
      (map_at new hx).symm.trans (congrArg (V.app newArgs) (map_at pm hj).symm)⟩)
  have baseAt (i j x : V.obj) (h₁ : V.atPair p i j) (h₂ : V.atPair newArgs j x) :
      V.atPair base i x :=
    (rel.2 _ _ (pair_domain pm h₁).1 (pair_domain new h₂).2).mpr ⟨j,h₁,h₂⟩
  have sb : V.sub (V.succ n) (V.succ (V.succ n)) :=
    fun _ h => (V.mem_succ _ _).mpr (.inl h)
  have invol (i : V.obj) (ii : V.mem i (V.succ (V.succ n))) :
      V.atPair p (V.app p i) i := by
    rcases (V.mem_succ _ _).mp ii with ia | e
    · rcases (V.mem_succ _ _).mp ia with i0 | e
      · rw [map_at pm (prefixP _ i0)]
        exact prefixP _ i0
      · subst i
        rw [map_at pm pn]
        exact pa
    · subst i
      rw [map_at pm pa]
      exact pn
  apply (ext.2 _ _ uu ww).mpr
  refine ⟨q,V.succ n,τ,κ,ν,η,Low,base,oldArgs,newArgs,p,
    uA,wA,sb,uD,wD,lt,on,oe,⟨_,rfl,rankGap⟩,rank,bm,old,new,pm,?_,?_,?_,?_,
    ⟨_,rfl,oldTruth⟩,⟨_,rfl,newTruth⟩⟩
  · intro i j x hi hj px qx
    exact pi _ _ hi hj ((map_at pm px).trans (map_at pm qx).symm)
  · intro x xx
    obtain ⟨i,ii,eq⟩ := po _ xx
    exact ⟨i,ii,eq ▸ (pm.2 _ ii).2⟩
  · intro i hi
    refine ⟨V.app oldArgs i,(old.2 _ hi).2,?_⟩
    rcases (V.mem_succ _ _).mp hi with ih | e
    · rw [prior _ ih]
      exact baseAt _ _ _ (prefixP _ ih) (new.2 _ (sb _ hi)).2
    · subst i
      rw [sameLast]
      exact baseAt _ _ _ pn (new.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  · intro i ii
    exact ⟨V.app p i, V.app newArgs i,(pm.2 _ ii).2,(new.2 _ ii).2,
      baseAt _ _ _ (invol _ ii) (new.2 _ ii).2⟩

end IU13B1.RankClock
