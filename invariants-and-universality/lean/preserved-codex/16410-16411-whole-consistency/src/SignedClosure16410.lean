import MixedFlatten16410

/-! Generation of an arbitrary signed chart by literal letters.
The closed subset must belong to the same internal model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A C D : M.obj}

theorem signed_closure (T : SignedGroupChart M A) {X : M.obj} (unit : M.mem T.group.id X)
    (step : ∀ x a l, M.mem x T.group.carrier → M.mem x X →
      M.mem a T.letters → M.Map l M.one T.letters → M.atPair l M.empty a →
      M.mem (T.group.prod x (M.ordered M.one l)) X) :
    M.sub T.group.carrier X := by
  intro w hw
  obtain ⟨n,l,eq,nw,L,red⟩ := (T.word_iff _).mp hw
  obtain ⟨u,U,_⟩ := normalize T.word_iff L nw
  have last := original_reduced_prefix T.word_iff L L nw nw (fun _ i => i) (fun _ _ => rfl) red U
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) →
      ∀ x, M.atPair u i x → M.mem x X := by
    refine M.induct (push u (push X (M.env (M.succ n))))
      (fun s => M.mem (s 0) (s 3) → ∀ x, M.atPair (s 1) (s 0) x → M.mem x (s 2))
      (by sets16410) ?_ ?_
    · intro _ x hx
      have e := (map_at U.map hx).symm.trans (U.start.trans T.identity.symm)
      exact e.symm ▸ unit
    intro i iw ih h x hx
    change M.mem (M.succ i) (M.succ n) at h
    change M.atPair u (M.succ i) x at hx
    have hi := insertion_predecessor_row nw h
    have he := (M.mem_succ _ _).mpr (.inl hi)
    have a := (L.2 i hi).1
    have old := (U.map.2 _ iw).1
    obtain ⟨f,F,lastA,cf⟩ := singleton_word (opp := T.opposite) a
    have c := (T.word_iff _).mpr cf
    have move := product_single_step T.word_iff T.product old F lastA
    have ex : T.group.prod (M.app u i) (M.ordered M.one f) = x :=
      (step_unique ((T.word_iff _).mp old) ((T.word_iff _).mp (product_mem T.group old c))
        ((T.word_iff _).mp (U.map.2 _ (M.laws.infinity.1.2 _ iw)).1)
        move (U.step L nw hi)).trans (map_at U.map hx)
    exact ex ▸ step _ _ f old (ih he _ (U.map.2 _ iw).2) a F lastA
  exact all n nw ((M.mem_succ _ _).mpr (.inr rfl)) w
    ((last.trans eq.symm) ▸ (U.map.2 n nw).2)

theorem signed_split_singleton (L : SignedGroupChart M C) (R : SignedGroupChart M D)
    (T : SignedGroupChart M A)
    (cover : ∀ i, M.mem i A → M.mem i C ∨ M.mem i D)
    {a l : M.obj} (ha : M.mem a T.letters) (W : M.Map l M.one T.letters)
    (tip : M.atPair l M.empty a) :
    M.mem (M.ordered M.one l) L.group.carrier ∨ M.mem (M.ordered M.one l) R.group.carrier := by
  obtain ⟨i,t,hi,ht,rfl⟩ := (T.signed.letters _).mp ha
  have go {B : M.obj} (Y : SignedGroupChart M B) (hb : M.mem i B) :
      M.mem (M.ordered M.one l) Y.group.carrier := by
    have mem : M.mem (M.ordered i t) Y.letters := (Y.signed.letters _).mpr ⟨_,_,hb,ht,rfl⟩
    have single (j) (hj : M.mem j M.one) : M.app l j = M.ordered i t := by
      have eq : j = M.empty := ((M.mem_succ _ _).mp hj).resolve_left (M.laws.empty_spec _) 
      exact eq.symm ▸ map_at W tip
    have V : M.Map l M.one Y.letters := by
      exact ⟨W.1,fun j hj => ⟨(single _ hj).symm ▸ mem,(W.2 _ hj).2⟩⟩
    exact (Y.word_iff _).mpr (code_read.mpr
      ⟨M.laws.infinity.1.2 _ M.laws.infinity.1.1,V,singleton_reduced V⟩)
  exact (cover i hi).imp (go L) (go R)
end IU16410.DouchaMixed
