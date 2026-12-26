import IU311InternalGenericSupplies

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 7800

def DenseColorSupply (M : Model.{u}) (d layout src : M.obj) :=
  ∀ i, M.mem i d → ∀ a, Small M a → M.sub a d → ∀ w : N M,
    ∃ j, M.mem j d ∧ ¬ M.mem j a ∧ read M layout j = read M layout i ∧
      IU821FO.InCyl (view M (read M src j)) w

def GenuineColors (M : Model.{u}) (d n layout : M.obj) :=
  ∀ i, M.mem i d → M.sub (read M layout i) n ∧ read M layout i ≠ M.empty

variable {d n layout src : M.obj}

theorem board_color {i : M.obj} (hs : ArrayOn M d src) (inj : Injects M d src)
    (pal : GenuineColors M d n layout) (hi : M.mem i d) :
    Col M n (presented M n d layout src) (read M src i) (read M layout i) := by
  intro j
  constructor
  · intro h
    have hn := (pal i hi).1 j h
    exact ⟨hn,(presentation_spec hs hn).mpr ⟨i,hi,h,rfl⟩⟩
  · rintro ⟨hn,h⟩
    obtain ⟨k,hk,hj,e⟩ := (presentation_spec hs hn).mp h
    rw [inj _ _ hi hk e.symm]
    exact hj

theorem current_mark_legal {a p : M.obj} (hs : ArrayOn M d src) (inj : Injects M d src)
    (pal : GenuineColors M d n layout)
    (mark : ColoredMark M d n (presented M n d layout src) layout a p) :
    ∀ i, M.mem i a → ∃ j, M.mem j d ∧ read M src j = read M p i ∧ read M layout j = read M layout i := by
  intro i hi
  obtain ⟨j,kj,k⟩ := seen_of_color (pal _ (mark.slots _ hi)).2 (mark.color _ hi)
  obtain ⟨u,ud,_,e⟩ := (presentation_spec hs kj).mp k
  have first := board_color hs inj pal ud
  have second := mark.color _ hi
  refine ⟨u,ud,e,M.ext _ _ ?_⟩
  intro j
  rw [e] at first
  exact (first j).trans (second j).symm

theorem source_value_fresh_near {i v B : M.obj} (hs : ArrayOn M d src) (inj : Injects M d src)
    (supply : DenseColorSupply M d layout src) (hi : M.mem i d)
    (vr : M.mem v (Cantor M)) (small : Small M B) (width : N M) :
    ∃ k, M.mem k d ∧ read M layout k = read M layout i ∧
      ¬ M.mem (read M src k) B ∧ Near M width v (read M src k) := by
  obtain ⟨s,readS⟩ := IU823FO.replace B (f:=slotOfValue M d src) (vSlotOfValue (V.root M))
  have sf := small.image (vSlotOfValue (V.root M)) (b:=s)
    (fun y => (readS y).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  let A := cut M d (fun j => M.mem j s)
  have e (j) : M.mem j A ↔ M.mem j d ∧ M.mem j s := mem_cut _ (by obj311) _
  have sa : Small M A := sf.subset (fun j hj => ((e j).mp hj).2)
  have ad : M.sub A d := fun j hj => ((e j).mp hj).1
  obtain ⟨k,kd,kfresh,eq,word⟩ := supply i hi A sa ad (IU821FO.Cyl (view M v) width)
  refine ⟨k,kd,eq,fun h => kfresh ((e k).mpr ⟨kd,(readS k).mpr ⟨_,h,by rw [slotOfValue_at inj kd]⟩⟩),?_⟩
  intro j hj
  have same := IU821FO.agreeCyl word j hj
  exact (view_mem vr j).symm.trans
    (Iff.trans (by rw [same]) (view_mem (hs.2 _ kd) j))

theorem source_fills_slot {a p i : M.obj} (hs : ArrayOn M d src) (inj : Injects M d src)
    (pal : GenuineColors M d n layout) (supply : DenseColorSupply M d layout src)
    (mark : ColoredMark M d n (presented M n d layout src) layout a p) (hi : M.mem i d) :
    ∃ b z, ColoredMark M d n (presented M n d layout src) layout b z ∧ M.sub a b ∧ M.sub p z ∧ M.mem i b := by
  by_cases e : M.mem i a
  · exact ⟨a,p,mark,fun _ h => h,fun _ h => h,e⟩
  obtain ⟨k,kd,colour,unused,_⟩ := source_value_fresh_near hs inj supply hi
    ((M.power_spec _ _).mpr (empty_sub M.omega)) (finite_values mark.small mark.array) 0
  have col := board_color hs inj pal kd
  rw [colour] at col
  obtain ⟨b,z,m,subp,subr,present,_⟩ := insert_colored mark hi e (hs.2 _ kd) unused col
  exact ⟨b,z,m,subp,subr,present⟩

theorem source_places_value {a p v : M.obj} (hs : ArrayOn M d src) (inj : Injects M d src)
    (pal : GenuineColors M d n layout) (rich : Rich M d layout)
    (mark : ColoredMark M d n (presented M n d layout src) layout a p)
    (seen : Seen M n (presented M n d layout src) v) :
    ∃ b z, ColoredMark M d n (presented M n d layout src) layout b z ∧
      M.sub a b ∧ M.sub p z ∧ M.mem v (Values M z) := by
  by_cases e : M.mem v (Values M p)
  · exact ⟨a,p,mark,fun _ h => h,fun _ h => h,e⟩
  obtain ⟨k,kn,h⟩ := seen
  obtain ⟨i,id',_,rfl⟩ := (presentation_spec hs kn).mp h
  obtain ⟨j,hj,free,colour⟩ := rich i id' a mark.small
  have co := board_color hs inj pal id'
  rw [← colour] at co
  obtain ⟨b,z,m,ab,pz,_,mem⟩ := insert_colored mark hj free (hs.2 _ id') e co
  exact ⟨b,z,m,ab,pz,(mem_values _ _).mpr ⟨hs.2 _ id',j,mem⟩⟩

theorem source_fills_box {a p y s : M.obj} (hs : ArrayOn M d src) (inj : Injects M d src)
    (pal : GenuineColors M d n layout) (supply : DenseColorSupply M d layout src)
    (old : ColoredMark M d n (presented M n d layout src) layout a p)
    (fit : Fits M d p y) (ss : Small M s) (sd : M.sub s d) (width : N M) :
    ∃ b z, ColoredMark M d n (presented M n d layout src) layout b z ∧
      M.sub a b ∧ M.sub p z ∧ ∀ v, Fits M d z v → cylinder M s width y v := by
  let c := finiteComplement M s a
  have cs : Small M c := ss.subset fun i hi => ((mem_finiteComplement a i).mp hi).1
  have cd : M.sub c d := fun i hi => sd _ ((mem_finiteComplement a i).mp hi).1
  have sep (i) (ha : M.mem i a) : ¬ M.mem i c := fun h => ((mem_finiteComplement a i).mp h).2 ha
  let T := presented M n d layout src
  let pool (i : M.obj) := cut M (Cantor M) (fun v =>
    Col M n T v (read M layout i) ∧ Near M width (read M y i) v)
  obtain ⟨H,_,readH⟩ := map_exists c (f:=pool) (by unfold pool Col Near; obj311)
  have spec (i) (hi : M.mem i c) (v) :
      M.mem v (read M H i) ↔ M.mem v (Cantor M) ∧ Col M n T v (read M layout i) ∧ Near M width (read M y i) v := by
    rw [readH _ hi]
    exact mem_cut _ (by unfold Col Near; obj311) _
  have fresh (i) (hi : M.mem i c) (B) (small : Small M B) :
      ∃ v, M.mem v (read M H i) ∧ ¬ M.mem v B := by
    obtain ⟨k,kd,col,notin,near⟩ := source_value_fresh_near hs inj supply (cd _ hi) (fit.1.2 _ (cd _ hi)) small width
    have e := board_color hs inj pal kd
    rw [col] at e
    exact ⟨_, (spec _ hi _).mpr ⟨hs.2 _ kd,e,near⟩,notin⟩
  obtain ⟨q,on,iq,pack⟩ := finite_packing (domains:=H) cs (finite_values old.small old.array) fresh
  have data (i) (hi : M.mem i c) := (spec i hi _).mp (pack i hi).1
  have filled : Filled M n T c layout (Values M p) q :=
    ⟨⟨on,fun i hi => (data _ hi).1⟩,iq,fun i hi => ⟨(data _ hi).2.1,(pack _ hi).2⟩⟩
  refine ⟨plusSet M a c,plusSet M p q,filled_extends_mark old cs cd sep filled,
    fun _ h => (plus_mem _ _ _ _).mpr (.inl h),fun _ h => (plus_mem _ _ _ _).mpr (.inl h),?_⟩
  intro v hv i hi k hk
  by_cases seen : M.mem i a
  · have r := (old.array.1 _).mpr ⟨i,seen,rfl⟩
    have eq : read M y i = read M v i :=
      (read_on fit.1.1 (fit.2 _ r)).trans
        (read_on hv.1.1 (hv.2 _ ((plus_mem _ _ _ _).mpr (.inl r)))).symm
    rw [eq]
  · have ic := (mem_finiteComplement a i).mpr ⟨hi,seen⟩
    have eq := read_on hv.1.1 (hv.2 _ ((plus_mem _ _ _ _).mpr (.inr ((on _).mpr ⟨i,ic,rfl⟩))))
    rw [eq]
    exact (data _ ic).2.2 k hk

end IU311Internal

#print axioms IU311Internal.source_fills_box
