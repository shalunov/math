import DouchaFactorCompression16410

/-! Literal reindex of the original cut coordinates after replacing a
given nonempty interval by one row. No tree or cost rule is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

theorem collapse_succ_le {i k : M.obj} (ki : M.mem k M.omega) (h : M.mem i k) :
    M.succ i = k ∨ M.mem (M.succ i) k := by
  have iω := M.omega_ord.1 _ ki _ h
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ iω) ki with e|p|p
  · exact .inl e
  · exact .inr p
  · rcases (M.mem_succ _ _).mp p with r|r
    · exact (not_self M k (M.omega_ord.2.1 _ ki _ h _ r)).elim
    · exact (not_self M _ (r ▸ h)).elim

theorem collapse_zero_bound {k : M.obj} (hk : M.mem k M.omega) :
    M.mem M.empty (M.succ k) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hk with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

theorem collapse_cut_below {a b n : M.obj} (hn : M.mem n M.omega)
    (hb : M.mem b (M.succ n)) (ab : M.mem a b) : M.mem a n := by
  rcases (M.mem_succ _ _).mp hb with h|e
  · exact M.omega_ord.2.1 _ hn _ h _ ab
  · exact e ▸ ab

private theorem identity_on_sub {A B : M.obj} (sub : M.sub A B) :
    ∃ f, M.Map f A B ∧ ∀ i, M.mem i A → M.app f i = i := by
  obtain ⟨f,F⟩ := M.relate A B (M.env B) (fun s => s 1 = s 0) (by sets16410)
  exact ⟨f,F.map (fun i hi => ⟨i,sub _ hi,rfl,fun _ _ e => e⟩)⟩

/-- First cut map: old offset begins at b, new offset at succ a.
The old image of the new placeholder's two endpoints is a,b. -/
structure CollapseIndex (M : ZFCModel.{0}) (n a b m s old next lift : M.obj) : Prop where
  len : M.mem m M.omega
  suffixLen : M.mem s M.omega
  oldOff : NatOffset M b old
  newOff : NatOffset M (M.succ a) next
  oldEnd : M.app old s = n
  newEnd : M.app next s = m
  map : M.Map lift (M.succ m) (M.succ n)
  before : ∀ i, M.mem i (M.succ a) → M.app lift i = i
  after : ∀ i, M.mem i (M.succ s) → M.app lift (M.app next i) = M.app old i
  order : ∀ i j, M.mem i (M.succ m) → M.mem j (M.succ m) → (M.mem i j ↔ M.mem (M.app lift i) (M.app lift j))

theorem collapse_index (M : ZFCModel.{0}) {n a b : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n)) :
    ∃ m s old next lift, CollapseIndex M n a b m s old next lift := by
  have an := collapse_cut_below hn bn ab
  have aω := M.omega_ord.1 _ hn _ an
  have bω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ bn
  have saω := M.laws.infinity.1.2 _ aω
  obtain ⟨old,O⟩ := nat_offset_exists bω
  obtain ⟨s,sω,Oend⟩ := nat_offset_suffix_length O bω hn (((M.mem_succ _ _).mp bn).elim Or.inr Or.inl)
  obtain ⟨next,N⟩ := nat_offset_exists saω
  let m := M.app next s
  have mω := (N.map.2 _ sω).1
  have ssω := M.laws.infinity.1.2 _ sω
  obtain ⟨u,U,uRead⟩ := identity_on_sub (A := M.succ a) (B := M.succ n) (fun _ h =>
    ((M.mem_succ _ _).mp h).elim
      (fun lt => (M.mem_succ _ _).mpr (.inl (M.omega_ord.2.1 _ hn _ an _ lt)))
      (fun eq => (M.mem_succ _ _).mpr (.inl (eq.symm ▸ an))))
  obtain ⟨r,R⟩ := M.relate (M.succ s) (M.succ n) (M.env old)
    (fun x => M.atPair (x 2) (x 0) (x 1)) (by sets16410)
  change M.Rel (M.succ s) (M.succ n) r (M.atPair old) at R
  obtain ⟨V,vRead⟩ := R.map (fun i hi => by
    have iω := M.omega_ord.1 _ ssω _ hi
    refine ⟨_,?_,(O.map.2 _ iω).2,fun _ _ h => (map_at O.map h).symm⟩
    rcases (M.mem_succ _ _).mp hi with lt|eq
    · exact (M.mem_succ _ _).mpr (.inl (Oend ▸ (nat_offset_order O iω sω).mp lt))
    · exact (M.mem_succ _ _).mpr (.inr (eq.symm ▸ Oend)))
  obtain ⟨lift,J⟩ := join_maps N ssω U V
  have endpoint : M.app next (M.succ s) = M.succ m := N.step s sω
  have before (i) (hi : M.mem i (M.succ a)) : M.app lift i = i :=
    (J.left i hi).trans (uRead i hi)
  have after (i) (hi : M.mem i (M.succ s)) : M.app lift (M.app next i) = M.app old i :=
    (J.right i hi).trans (map_at O.map (vRead i hi)).symm
  have liftMap : M.Map lift (M.succ m) (M.succ n) := endpoint ▸ J.map
  have inc (i j) (hi : M.mem i (M.succ m)) (hj : M.mem j (M.succ m)) (lt : M.mem i j) :
      M.mem (M.app lift i) (M.app lift j) := by
    have pi := (nat_offset_partition N ssω i).mp (endpoint.symm ▸ hi)
    have pj := (nat_offset_partition N ssω j).mp (endpoint.symm ▸ hj)
    rcases pi with iL|⟨u,us,ui⟩ <;> rcases pj with jL|⟨v,vs,vj⟩
    · rw [before i iL,before j jL]
      exact lt
    · have iB : M.mem i b := ((M.mem_succ _ _).mp iL).elim
        (fun h => M.omega_ord.2.1 _ bω _ ab _ h) (fun e => e.symm ▸ ab)
      have vω := M.omega_ord.1 _ ssω _ vs
      have ev := map_at N.map vj
      rw [before i iL,← ev,after v vs]
      exact (nat_offset_partition O vω _).mpr (.inl iB)
    · have uω := M.omega_ord.1 _ ssω _ us
      have bad := M.omega_ord.2.1 _ saω _ jL _ lt
      exact (nat_offset_disjoint N uω ((map_at N.map ui).symm ▸ bad)).elim
    · have uω := M.omega_ord.1 _ ssω _ us
      have vω := M.omega_ord.1 _ ssω _ vs
      have eu := map_at N.map ui
      have ev := map_at N.map vj
      have le' := (nat_offset_order N uω vω).mpr (ev.symm ▸ (eu.symm ▸ lt))
      rw [← eu,← ev,after u us,after v vs]
      exact (nat_offset_order O uω vω).mp le'
  refine ⟨m,s,old,next,lift,mω,sω,O,N,Oend,rfl,liftMap,before,after,fun i j hi hj => ⟨inc i j hi hj,?_⟩⟩
  intro h
  have iω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ mω) _ hi
  have jω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ mω) _ hj
  rcases M.omega_ord.2.2 _ _ iω jω with e|l|r
  · exact (not_self M _ (e ▸ h)).elim
  · exact l
  · have q := inc j i hj hi r
    have iw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ (liftMap.2 _ hi).1
    exact (not_self M _ (M.omega_ord.2.1 _ iw _ q _ h)).elim

theorem collapse_index_boundaries {n a b m s old next lift : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (K : CollapseIndex M n a b m s old next lift) :
    M.mem a m ∧ M.app lift M.empty = M.empty ∧ M.app lift m = n ∧
      M.app lift a = a ∧ M.app lift (M.succ a) = b := by
  have aω := M.omega_ord.1 _ hn _ (collapse_cut_below hn bn ab)
  refine ⟨?_,K.before _ (collapse_zero_bound aω),?_,
    K.before _ ((M.mem_succ _ _).mpr (.inr rfl)),?_⟩
  · rw [← K.newEnd]
    exact (nat_offset_partition K.newOff K.suffixLen _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  · rw [← K.newEnd,K.after _ ((M.mem_succ _ _).mpr (.inr rfl)),K.oldEnd]
  · have e := K.after M.empty (collapse_zero_bound K.suffixLen)
    rw [K.newOff.start,K.oldOff.start] at e
    exact e

/-- Relative position in an arbitrary compressed subwindow is exactly
relative position between its two lifted original cut endpoints. -/
theorem collapse_subwindow_containment {n a b m s old next lift i j t : M.obj}
    (K : CollapseIndex M n a b m s old next lift)
    (hi : M.mem i (M.succ m)) (hj : M.mem j (M.succ m)) (ht : M.mem t (M.succ m)) :
    (M.mem t j ∧ ¬ M.mem t i) ↔
      M.mem (M.app lift t) (M.app lift j) ∧ ¬M.mem (M.app lift t) (M.app lift i) := by
  rw [K.order t j ht hj,K.order t i ht hi]

/-- Collapse any accompanying word/tag graph using exactly the
same two offsets. No value outside the replaced interval is changed. -/
theorem collapse_tape {V n a b m s old next lift w v : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (K : CollapseIndex M n a b m s old next lift)
    (W : M.Map w n V) (hv : M.mem v V) :
    ∃ q, M.Map q m V ∧ M.app q a = v ∧
      (∀ t, M.mem t a → M.app q t = M.app w t) ∧
      ∀ t, M.mem t s → M.app q (M.app next t) = M.app w (M.app old t) := by
  obtain ⟨l,L,lr⟩ := restrict_map W (fun _ h =>
    M.omega_ord.2.1 _ hn _ (collapse_cut_below hn bn ab) _ h)
  obtain ⟨l',L',pre,atA⟩ := append_map L hv
  obtain ⟨r,R,rr⟩ := shift_restrict_map K.oldOff K.suffixLen K.oldEnd W
  obtain ⟨q,J⟩ := join_maps K.newOff K.suffixLen L' R
  have here := (J.left a ((M.mem_succ _ _).mpr (.inr rfl))).trans (map_at L' atA)
  refine ⟨q,K.newEnd ▸ J.map,here,fun t ht => ?_,fun t ht => (J.right t ht).trans (rr t ht)⟩
  exact (J.left t ((M.mem_succ _ _).mpr (.inl ht))).trans
    ((map_at L' (pre _ _ (L.2 _ ht).2)).trans (lr t ht))

/-- For every retained row, its literal old index and the next old cut
are unchanged (from the corresponding prefix or common suffix). -/
theorem collapse_retained {n a b m s old next lift w q t : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (K : CollapseIndex M n a b m s old next lift)
    (before : ∀ t, M.mem t a → M.app q t = M.app w t)
    (after : ∀ t, M.mem t s → M.app q (M.app next t) = M.app w (M.app old t))
    (ht : M.mem t m) (ne : t ≠ a) :
    M.mem (M.app lift t) n ∧
      (M.mem (M.app lift t) a ∨ ¬ M.mem (M.app lift t) b) ∧
      M.app q t = M.app w (M.app lift t) ∧ M.app lift (M.succ t) = M.succ (M.app lift t) := by
  rcases (nat_offset_partition K.newOff K.suffixLen t).mp (K.newEnd.symm ▸ ht) with l|⟨j,js,jt⟩
  · rcases (M.mem_succ _ _).mp l with l|e
    · have aN := collapse_cut_below hn bn ab
      have aω := M.omega_ord.1 _ hn _ aN
      have eq := K.before t ((M.mem_succ _ _).mpr (.inl l))
      have se := K.before (M.succ t)
        ((M.mem_succ _ _).mpr ((collapse_succ_le aω l).elim Or.inr Or.inl))
      rw [eq,se]
      exact ⟨M.omega_ord.2.1 _ hn _ aN _ l,.inl l,before t l,rfl⟩
    · exact (ne e).elim
  · have jω := M.omega_ord.1 _ K.suffixLen _ js
    have e := map_at K.newOff.map jt
    have k := K.after j ((M.mem_succ _ _).mpr (.inl js))
    have sN : M.mem (M.succ j) (M.succ s) :=
      (M.mem_succ _ _).mpr ((collapse_succ_le K.suffixLen js).elim Or.inr Or.inl)
    have se := K.after (M.succ j) sN
    rw [K.newOff.step _ jω,K.oldOff.step _ jω] at se
    rw [← e,k,se]
    exact ⟨K.oldEnd ▸ (nat_offset_order K.oldOff jω K.suffixLen).mp js,
      .inr (nat_offset_disjoint K.oldOff jω),after j js,rfl⟩

end IU16410.DouchaMixed
