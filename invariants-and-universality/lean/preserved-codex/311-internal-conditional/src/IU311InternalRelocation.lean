import IU311InternalMoveMarked

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 7800

variable {d layout a b p q h : M.obj}

structure SameMarkedValues (M : Model.{u}) (d layout a b x y h : M.obj) : Prop where
  aSmall : Small M a
  aSub : M.sub a d
  bSub : M.sub b d
  source : ArrayOn M a x
  target : ArrayOn M b y
  graph : On M a h
  inject : Injects M a h
  onto : ∀ j, M.mem j b ↔ ∃ i, M.mem i a ∧ read M h i = j
  color : ∀ i, M.mem i a → read M layout (read M h i) = read M layout i
  value : ∀ i, M.mem i a → read M y (read M h i) = read M x i

def markedInverse (M : Model.{u}) (a h j : M.obj) :=
  pick M.empty (fun i => M.mem i a ∧ read M h i = j)

theorem vMarkedInverse {Γ : Type u} {A : Ctx M Γ} {y : Γ → M.obj} (hy : V A y) :
    V A (fun s => markedInverse M a h (y s)) := by
  unfold markedInverse
  apply V.pick (V.const _)
  exact ((V.last A).mem (V.const a)).and (((V.const h).rd (V.last A)).eq hy.up)

theorem markedInverse_of (e : SameMarkedValues M d layout a b p q h) {i : M.obj} (ha : M.mem i a) :
    markedInverse M a h (read M h i) = i :=
  pick_spec ⟨ha,rfl⟩ fun _ z => e.inject _ _ z.1 ha z.2

theorem markedInverse_spec (e : SameMarkedValues M d layout a b p q h) {j : M.obj} (hb : M.mem j b) :
    M.mem (markedInverse M a h j) a ∧ read M h (markedInverse M a h j) = j := by
  obtain ⟨i,ha,rfl⟩ := (e.onto j).mp hb
  rw [markedInverse_of e ha]
  exact ⟨ha,rfl⟩

theorem disjoint_mark_swap (e : SameMarkedValues M d layout a b p q h)
    (sep : ∀ i, M.mem i a → ¬ M.mem i b) :
    ∃ f, MarkSwap M d layout f a b p q := by
  let perm (i : M.obj) := if M.mem i a then read M h i else if M.mem i b then markedInverse M a h i else i
  obtain ⟨f,hf,r⟩ := map_exists d (f:=perm) (by
    unfold perm
    apply V.ite (by obj311) (by obj311)
    exact V.ite (by obj311) (vMarkedInverse (V.root M)) (V.root M))
  have stepA (i) (hi : M.mem i a) : read M f i = read M h i := by
    rw [r i (e.aSub _ hi)]
    exact ite_eq_left hi
  have stepB (i) (hi : M.mem i b) : read M f i = markedInverse M a h i := by
    rw [r i (e.bSub _ hi)]
    unfold perm
    rw [ite_eq_right (show ¬ M.mem i a from fun ea => sep _ ea hi),ite_eq_left hi]
  have stepC (i) (hi : M.mem i d) (ha : ¬ M.mem i a) (hb : ¬ M.mem i b) :
      read M f i = i := by
    rw [r i hi]
    unfold perm
    rw [ite_eq_right ha,ite_eq_right hb]
  have dst (i) (hi : M.mem i a) : M.mem (read M h i) b := (e.onto _).mpr ⟨_,hi,rfl⟩
  have pair (i) (hi : M.mem i d) : M.mem (read M f i) d ∧
      read M f (read M f i) = i ∧ read M layout (read M f i) = read M layout i := by
    by_cases ha : M.mem i a
    · rw [stepA i ha,stepB _ (dst i ha),markedInverse_of e ha]
      exact ⟨e.bSub _ (dst i ha),rfl,e.color _ ha⟩
    by_cases hb : M.mem i b
    · have ea := markedInverse_spec e hb
      rw [stepB i hb,stepA _ ea.1,ea.2]
      exact ⟨e.aSub _ ea.1,rfl,(e.color _ ea.1).symm.trans (congrArg (read M layout) ea.2)⟩
    rw [stepC i hi ha hb,stepC i hi ha hb]
    exact ⟨hi,rfl,rfl⟩
  refine ⟨f,⟨hf,fun i hi => (pair i hi).1,fun i hi => (pair i hi).2.1,
    fun i hi => (pair i hi).2.2,fun _ _ h => (M.empty_spec _ h).elim⟩,e.aSub,e.bSub,e.source,e.target,?_,?_⟩
  · intro i hi
    refine ⟨fun hb => ?_,fun fA => ?_⟩
    · rw [stepB i hb]
      exact (markedInverse_spec e hb).1
    · by_cases ha : M.mem i a
      · rw [stepA i ha] at fA
        exact (sep _ fA (dst i ha)).elim
      · by_cases hb : M.mem i b
        · exact hb
        · rw [stepC i hi ha hb] at fA
          exact (ha fA).elim
  · intro i hi
    have e' := markedInverse_spec e hi
    rw [stepB i hi]
    exact (congrArg (read M q) e'.2).symm.trans (e.value _ e'.1)

def slotOfValue (M : Model.{u}) (d x v : M.obj) :=
  pick M.empty (fun i => M.mem i d ∧ read M x i = v)

theorem vSlotOfValue {Γ : Type u} {A : Ctx M Γ} {v : Γ → M.obj}
    {x : M.obj} (hv : V A v) : V A (fun s => slotOfValue M d x (v s)) := by
  unfold slotOfValue
  apply V.pick (V.const _)
  exact ((V.last A).mem (V.const d)).and (((V.const x).rd (V.last A)).eq hv.up)

theorem slotOfValue_at {x i : M.obj} (inj : Injects M d x) (hi : M.mem i d) :
    slotOfValue M d x (read M x i) = i :=
  pick_spec ⟨hi,rfl⟩ fun _ h => inj _ _ h.1 hi h.2

theorem slotOfValue_found {x v : M.obj} (inj : Injects M d x)
    (has : ∃ i, M.mem i d ∧ read M x i = v) :
    M.mem (slotOfValue M d x v) d ∧ read M x (slotOfValue M d x v) = v := by
  obtain ⟨i,hi,rfl⟩ := has
  rw [slotOfValue_at inj hi]
  exact ⟨hi,rfl⟩

/-- Extract the exact finitely many source slots and color-preserving
bijection for an internally finite rearrangement of an actual board. -/
theorem extract_source_mark {x : M.obj} (hx : ArrayOn M d x) (inj : Injects M d x)
    (bs : Small M b) (bd : M.sub b d) (hq : ArrayOn M b q) (iq : Injects M b q)
    (legit : ∀ i, M.mem i b → ∃ j, M.mem j d ∧ read M x j = read M q i ∧
      read M layout j = read M layout i) :
    ∃ a h, SameMarkedValues M d layout b a q (fixSlots M a x) h := by
  let r := fun i => slotOfValue M d x (read M q i)
  have rV : V (base M) r := vSlotOfValue ((V.const q).rd (V.root M))
  have rx (i) (hi : M.mem i b) : M.mem (r i) d ∧ read M x (r i) = read M q i ∧
      read M layout (r i) = read M layout i := by
    obtain ⟨j,hj,value,colour⟩ := legit _ hi
    unfold r
    rw [← value,slotOfValue_at inj hj]
    exact ⟨hj,rfl,colour⟩
  obtain ⟨a,has⟩ := IU823FO.replace b rV
  obtain ⟨h,ha,eh⟩ := map_exists b rV
  have ad : M.sub a d := fun j hj => by
    obtain ⟨i,hi,rfl⟩ := (has j).mp hj
    exact (rx i hi).1
  refine ⟨a,h,bs,bd,ad,hq,restrict_array ad hx,ha,?_,?_,?_,?_⟩
  · intro i j hi hj e
    rw [eh i hi,eh j hj] at e
    exact iq _ _ hi hj ((rx i hi).2.1.symm.trans (e ▸ (rx j hj).2.1))
  · intro j
    exact (has j).trans (exists_congr fun i => and_congr_right fun hi => by rw [eh _ hi]; exact eq_comm)
  · intro i hi
    rw [eh i hi]
    exact (rx _ hi).2.2
  · intro i hi
    have sub : M.mem (read M h i) a := (has _).mpr ⟨i,hi,eh i hi⟩
    rw [read_fixed _ _ _ sub,eh _ hi]
    exact (rx _ hi).2.1


/-- Two finite disjoint swaps transport between arbitrary matched
marks, including intersecting domains and nontrivial finite cycles. -/
theorem arbitrary_mark_available {L n H w : M.obj} (rich : Rich M d layout)
    (iso : SameMarkedValues M d layout a b p q h)
    (observe : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x) :
    Available M d p L w ↔ Available M d q L w := by
  have hbS := iso.aSmall.image (f:=read M h) ((V.const h).rd (V.root M)) (b:=b) iso.onto
  let supply (i : M.obj) := cut M d (fun j => read M layout j = read M layout i)
  obtain ⟨S,_,readS⟩ := map_exists a (f:=supply) (by unfold supply; obj311)
  have exactS (i) (hi : M.mem i a) (j) :
      M.mem j (read M S i) ↔ M.mem j d ∧ read M layout j = read M layout i := by
    rw [readS _ hi]
    exact mem_cut _ (by obj311) _
  obtain ⟨pack,packOn,packInj,packFit⟩ := finite_packing (domains:=S) iso.aSmall
    (iso.aSmall.union hbS) (by
      intro i hi z hz
      obtain ⟨j,jd,new,eq⟩ := rich _ (iso.aSub _ hi) z hz
      exact ⟨j,(exactS i hi j).mpr ⟨jd,eq⟩,new⟩)
  obtain ⟨c,hc⟩ := IU823FO.replace a (f:=read M pack) ((V.const pack).rd (V.root M))
  have cc (j) : M.mem j c ↔ ∃ i, M.mem i a ∧ read M pack i = j :=
    (hc j).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)
  have info (i) (hi : M.mem i a) := (exactS i hi _).mp (packFit _ hi).1
  have cd : M.sub c d := fun j hj => by
    obtain ⟨i,hi,rfl⟩ := (cc j).mp hj
    exact (info i hi).1
  have ac (i) (hi : M.mem i a) : ¬ M.mem i c := by
    intro e
    obtain ⟨j,hj,eq⟩ := (cc i).mp e
    exact (packFit j hj).2 ((plus_mem _ _ _ _).mpr (.inl (eq.symm ▸ hi)))
  have bc (i) (hi : M.mem i b) : ¬ M.mem i c := by
    intro e
    obtain ⟨j,hj,eq⟩ := (cc i).mp e
    exact (packFit j hj).2 ((plus_mem _ _ _ _).mpr (.inr (eq.symm ▸ hi)))
  let fix := fun j => markedInverse M a pack j
  obtain ⟨z,hz,ez⟩ := map_exists c (f:=fun j => read M p (fix j))
    ((V.const p).rd (vMarkedInverse (V.root M) (a:=a) (h:=pack)))
  have eqFix (i) (hi : M.mem i a) : fix (read M pack i) = i :=
    pick_spec ⟨hi,rfl⟩ fun _ h => packInj _ _ h.1 hi h.2
  have val (i) (hi : M.mem i a) : read M z (read M pack i) = read M p i := by
    rw [ez _ ((cc _).mpr ⟨i,hi,rfl⟩),eqFix _ hi]
  have za : ArrayOn M c z := ⟨hz,fun j hj => by
    obtain ⟨i,hi,rfl⟩ := (cc j).mp hj
    rw [val _ hi]
    exact iso.source.2 _ hi⟩
  have A : SameMarkedValues M d layout a c p z pack :=
    ⟨iso.aSmall,iso.aSub,cd,iso.source,za,packOn,packInj,cc,fun i hi => (info i hi).2,val⟩
  obtain ⟨pS,pMatch⟩ := disjoint_mark_swap A ac
  let r (j : M.obj) := markedInverse M a h j
  obtain ⟨rev,onR,readR⟩ := map_exists b (f:=fun i => read M pack (r i))
    ((V.const pack).rd (vMarkedInverse (V.root M) (a:=a) (h:=h)))
  have eR (j) (hj : M.mem j b) : M.mem (r j) a ∧ read M h (r j) = j :=
    markedInverse_spec iso hj
  have inR (i) (hi : M.mem i a) : M.mem (read M h i) b := (iso.onto _).mpr ⟨i,hi,rfl⟩
  have B : SameMarkedValues M d layout b c q z rev := by
    refine ⟨hbS,iso.bSub,cd,iso.target,za,onR,?_,?_,?_,?_⟩
    · intro i j hi hj e
      rw [readR i hi,readR j hj] at e
      have eq := packInj _ _ (eR i hi).1 (eR j hj).1 e
      exact ((eR i hi).2).symm.trans (eq ▸ (eR j hj).2)
    · intro j
      rw [cc]
      refine ⟨?_,?_⟩
      · rintro ⟨i,hi,e⟩
        refine ⟨_,inR i hi,?_⟩
        rwa [readR _ (inR i hi),show r (read M h i) = i from markedInverse_of iso hi]
      · rintro ⟨i,hi,e⟩
        exact ⟨_,(eR i hi).1,(readR i hi).symm.trans e⟩
    · intro i hi
      rw [readR i hi,(info _ (eR i hi).1).2]
      exact (iso.color _ (eR i hi).1).symm.trans (congrArg (read M layout) (eR i hi).2)
    · intro i hi
      rw [readR i hi,val _ (eR i hi).1]
      exact (iso.value _ (eR i hi).1).symm.trans (congrArg (read M q) (eR i hi).2)
  obtain ⟨qS,qMatch⟩ := disjoint_mark_swap B bc
  exact (pMatch.transfers observe).trans (qMatch.transfers observe).symm

end IU311Internal

#print axioms IU311Internal.disjoint_mark_swap
#print axioms IU311Internal.extract_source_mark
#print axioms IU311Internal.arbitrary_mark_available
