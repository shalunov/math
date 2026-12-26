import IU311InternalLocationPull

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2750000
set_option maxRecDepth 8800

theorem combine_splits {d a r b s : M.obj} (first : Split M d a r) (last : Split M r b s) :
    Split M d (plusSet M a b) s := by
  refine ⟨fun i => ?_,fun i hi hs => ?_⟩
  · rw [first.1,last.1,plus_mem]
    exact ⟨fun h => h.elim (fun h => .inl (.inl h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr),
      fun h => h.elim (fun h => h.elim .inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h))⟩
  · exact ((plus_mem _ _ _ _).mp hi).elim (fun ha => first.2 i ha (last.right _ hs)) (fun hb => last.2 i hb hs)

theorem combine_glues {d a r b s x y z : M.obj} (first : Split M d a r) (last : Split M r b s)
    (hx : ArrayOn M a x) (hy : ArrayOn M b y) :
    glue M d a x (glue M r b y z) = glue M d (plusSet M a b) (plusSet M x y) z := by
  have merged := combine_splits first last
  have hxy := plus_array hx hy (fun i ha hb => first.2 i ha (last.left i hb))
  apply On.ext (glue_spec _ _ _ _).1 (glue_spec _ _ _ _).1
  intro i hi
  rcases (first.1 _).mp hi with a' | r'
  · rw [read_glue_left first _ _ _ a',read_glue_left merged _ _ _ ((plus_mem _ _ _ _).mpr (.inl a')),hxy.2.1 _ a']
  rcases (last.1 _).mp r' with b' | s'
  · rw [read_glue_right first _ _ _ r',read_glue_left last _ _ _ b',
      read_glue_left merged _ _ _ ((plus_mem _ _ _ _).mpr (.inr b')),hxy.2.2 _ b']
  · rw [read_glue_right first _ _ _ r',read_glue_right last _ _ _ s',read_glue_right merged _ _ _ s']

theorem place_fixed_role {d a f x : M.obj} :
    place M d a (fixSlots M a f) x = place M d a f x := by
  apply M.ext
  intro z
  unfold place
  rw [mem_cut _ (by board311),mem_cut _ (by board311)]
  exact and_congr_right fun _ => exists_congr fun i => and_congr_right fun hi => by rw [read_fixed _ _ _ hi]

variable {q a b c d f h : M.obj}

theorem split_role_mark {p ya : M.obj} (hLoc : Locations M q b d f) (pa : ArrayOn M q p)
    (asub : M.sub a q) (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b)
    (bs : ArrayOn M (finiteComplement M q a) ya) :
    place M d b f (glue M q a (fixSlots M a p) ya) =
      plusSet M (place M d c f p) (place M d (finiteComplement M b a)
        (fixSlots M (finiteComplement M b a) f) ya) := by
  let e := finiteComplement M b a
  let sp := complement_splits asub
  have eB : M.sub e b := fun i hi => ((mem_finiteComplement a i).mp hi).1
  have eq : M.sub e (finiteComplement M q a) := fun i hi => by
    obtain ⟨ib,ia⟩ := (mem_finiteComplement a i).mp hi
    exact (mem_finiteComplement a i).mpr ⟨hLoc.2.1 _ ib,ia⟩
  have sub := subloc hLoc eB
  have eLoc : Locations M (finiteComplement M q a) e d (fixSlots M e f) :=
    ⟨sub.1,eq,sub.2.2⟩
  have cs : M.sub c b := fun i hi => ((hc i).mp hi).2
  have grp := (sp.fits (restrict_array asub pa) bs).1
  apply M.ext
  intro z
  rw [plus_mem,place_iff hLoc grp,shared_place hLoc pa cs,place_iff eLoc bs]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases ha : M.mem i a
    · exact .inl ⟨i,(hc i).mpr ⟨ha,hi⟩,by rw [read_glue_left sp _ _ _ ha,read_fixed _ _ _ ha]⟩
    · have he := (mem_finiteComplement a i).mpr ⟨hi,ha⟩
      exact .inr ⟨i,he,by rw [read_glue_right sp _ _ _ (eq _ he),read_fixed _ _ _ he]⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · obtain ⟨ia,ib⟩ := (hc i).mp hi
      exact ⟨i,ib,by rw [read_glue_left sp _ _ _ ia,read_fixed _ _ _ ia]⟩
    · exact ⟨i,eB _ hi,by rw [read_glue_right sp _ _ _ (eq _ hi),read_fixed _ _ _ hi]⟩

/-- The actual differently located section theorem used by the
printed cross-marking argument. This works for coincident and
overlapping slot locations as well as disjoint roles. -/
theorem actual_ToSlices (ad : AD M) (asub : M.sub a q) (hLoc : Locations M q b d f)
    (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b)
    (fi : Injects M d h) (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega) :
    ToSlices M q a b c d f := by
  intro p hp W _Wdef residue
  let Q := finiteComplement M q a
  let e := finiteComplement M b a
  let spQ : Split M q a Q := complement_splits asub
  let pA := fixSlots M a p
  have ha : ArrayOn M a pA := restrict_array asub hp
  have cB : M.sub c b := fun i hi => ((hc i).mp hi).2
  have eB : M.sub e b := fun i hi => ((mem_finiteComplement a i).mp hi).1
  have eQ : M.sub e Q := fun i hi => by
    obtain ⟨ib,ia⟩ := (mem_finiteComplement a i).mp hi
    exact (mem_finiteComplement a i).mpr ⟨hLoc.2.1 _ ib,ia⟩
  let F := fixSlots M e f
  let C := fixSlots M c f
  let locC := subloc hLoc cB
  let part := subloc hLoc eB
  let locE : Locations M Q e d F := ⟨part.1,eQ,part.2.2⟩
  obtain ⟨A,pA'⟩ := slot_image_exists c C
  obtain ⟨B,pB⟩ := slot_image_exists e F
  have Asub : M.sub A d := fun z hz => by
    obtain ⟨i,hi,rfl⟩ := (pA' _).mp hz
    exact locC.2.2.2.2 i hi
  let R := finiteComplement M d A
  let sp1 : Split M d A R := complement_splits Asub
  have Bsub : M.sub B R := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (pB _).mp hz
    apply (mem_finiteComplement A _).mpr
    refine ⟨locE.2.2.2.2 i hi,fun inA => ?_⟩
    obtain ⟨j,hj,eq⟩ := (pA' _).mp inA
    rw [show C = fixSlots M c f from rfl,read_fixed _ _ _ hj,
      show F = fixSlots M e f from rfl,read_fixed _ _ _ hi] at eq
    have e := hLoc.2.2.2.1 _ _ (cB _ hj) (eB _ hi) eq
    exact ((mem_finiteComplement a i).mp hi).2 (e ▸ ((hc j).mp hj).1)
  let S := finiteComplement M R B
  let sp2 : Split M R B S := complement_splits Bsub
  let u := place M d c C p
  have au : ArrayOn M A u := (place_on_image locC pA' hp).1
  have up : u = place M d c f p := place_fixed_role
  have pulled := residual_tail_pull sp1 au (up.symm ▸ residue)
  have good := split_residual_sections ad sp2
    (fun i j hi hj e => fi i j (sp1.right _ hi) (sp1.right _ hj) e)
    (fun i hi => fn' i (sp1.right _ hi)) pulled
  have rel := residual_place_pull locE pB good
  apply residual_tail_lift spQ ha
  refine rel.mono fun z hz works => ?_
  let v := place M d e F z
  have hv : ArrayOn M B v := (place_on_image locE pB hz.1).1
  have clear := residual_tail_pull sp2 hv works
  have a' : ArrayOn M (plusSet M A B) (plusSet M u v) :=
    (plus_array au hv (fun i ia ib => sp1.2 i ia (Bsub _ ib))).1
  have mix := combine_splits sp1 sp2
  have resOut : Residual M d (plusSet M u v) W := residual_tail_lift mix a'
    (clear.mono fun y _ here => by rwa [combine_glues sp1 sp2 au hv] at here)
  rw [up,← split_role_mark hLoc hp asub hc hz.1] at resOut
  exact resOut


theorem complete_internal_cross {e g L R v : M.obj} (ad : AD M)
    (qi : Injects M q v) (qn : ∀ i, M.mem i q → M.mem (read M v i) M.omega)
    (l : StreamTable M d L) (r : StreamTable M e R)
    (la : Locations M q a d f) (lb : Locations M q b e g)
    (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b) :
    Residual M q M.empty (fun p => ¬ M.mem p (BadCross M q a b c d f L e g R)) := by
  obtain ⟨_,_,_,sA,_⟩ := l.table
  obtain ⟨_,_,iA,nA⟩ := sA.number
  obtain ⟨_,_,_,sB,_⟩ := r.table
  obtain ⟨_,_,iB,nB⟩ := sB.number
  exact actual_cross ad l r la lb hc
    (fun _ p => full_fixed_omegaMeet ad la.2.1 p qi qn)
    (fun _ p => full_fixed_omegaMeet ad lb.2.1 p qi qn)
    (full_FromSlices ad la.2.1 qi qn) (full_FromSlices ad lb.2.1 qi qn)
    (actual_ToSlices ad la.2.1 lb hc iB nB)
    (actual_ToSlices ad lb.2.1 la (fun i => (hc i).trans and_comm) iA nA)

theorem complete_internal_finite_witness {n L P layout f : M.obj} (ad : AD M)
    (hn : M.mem n M.omega) (real : Streams M d layout)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (colors : GenuineColors M d n layout) (bl : BoardList M d L)
    (read' : ∀ x, ArrayOn M d x → read M L x = observed M n P d layout x) :
    Residual M d M.empty (fun x => ¬ M.mem x (Misses M d L)) := by
  have s : StreamTable M d L := ⟨bl,layout,n,P,real,read'⟩
  have capture := actual_row_direction ad hn fi fn' real.rich colors bl read'
  have sustain := actual_sufficiency ad s (marked_omegaMeet_of_AD ad (empty_mark M d) fi fn')
    (fun _ _ adom => full_FromSlices ad adom fi fn')
  exact (capture.and sustain).mono fun x _ e bad => by
    rw [Misses,mem_cut _ (by cross311)] at bad
    exact bad.2 (fun w => ⟨e.1 w,e.2 w⟩)

end IU311Internal

#print axioms IU311Internal.actual_ToSlices
#print axioms IU311Internal.complete_internal_cross
#print axioms IU311Internal.complete_internal_finite_witness
