import IU311Supply
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {g n t a x layout b s d u : M.obj}

def pool (M : Model.{u}) (n h layout x i : M.obj) (l : N M) :=
  cut M (Cantor M) fun z => Col M n h z (read M layout i) ∧ Near M l (read M x i) z

def Occupied (M : Model.{u}) (n t a layout : M.obj) :=
  ∀ i, M.mem i a → Shape M n t (read M layout i) ∧ read M layout i ≠ M.empty

def Filled (M : Model.{u}) (n h a layout b f : M.obj) :=
  ArrayOn M a f ∧ Injects M a f ∧ ∀ i, M.mem i a →
    Col M n h (read M f i) (read M layout i) ∧ ¬ M.mem (read M f i) b

/-- Fill a cylinder on all the new slots, avoiding a common finite set.
In particular the domain may include holes in the prescribed prefix. -/
theorem fill (hg : Bank M g) (ht : Vector M n t)
    (ha : Small M a) (hs : Occupied M n t a layout)
    (hx : ArrayOn M a x) (l : N M) (hb : Small M b) :
    ∃ f, Filled M n (act M (build M g) n t) a layout b f ∧ cylinder M a l x f := by
  let h := act M (build M g) n t
  obtain ⟨r,_,he⟩ := map_exists a (f:=fun i => pool M n h layout x i l)
    (by unfold pool Col Near; obj311)
  have spec (i) (hi : M.mem i a) (z) : M.mem z (read M r i) ↔ M.mem z (Cantor M) ∧
      Col M n h z (read M layout i) ∧ Near M l (read M x i) z := by
    rw [he _ hi]
    unfold pool Col Near
    exact mem_cut _ (by obj311) _
  have fresh (i) (hi : M.mem i a) (s) (sf : Small M s) :
      ∃ y, M.mem y (read M r i) ∧ ¬ M.mem y s := by
    obtain ⟨hsh,hn⟩ := hs _ hi
    obtain ⟨D,hD,hc,hm⟩ := hsh.resolve_left hn
    have hd : Win M D := ⟨hD,hc⟩
    obtain ⟨j,hj,hno⟩ := hg.fresh hd 0 (hx.2 _ hi) l sf
    exact ⟨_,(spec _ hi _).mpr ⟨hg.real D hd 0 j,(point_column hg ht hd 0 j).mpr hm,hj⟩,hno⟩
  obtain ⟨f,hf,hin,fit⟩ := finite_packing ha hb fresh
  have hit (i) (hi : M.mem i a) := (spec _ hi _).mp (fit _ hi).1
  exact ⟨f,⟨⟨hf,fun i hi => (hit _ hi).1⟩,hin,fun i hi => ⟨(hit _ hi).2.1,(fit i hi).2⟩⟩,
    fun i hi => (hit _ hi).2.2⟩

theorem finite_patch {T : M.obj} (hs : Small M T) (hm : ∃ x, Fits M d u x)
    (ho : ∀ U, M.mem U T → OpenRel M d u U ∧ DenseRel M d u U) :
    ∃ x, Fits M d u x ∧ ∃ a, Small M a ∧ M.sub a d ∧ ∃ l : N M,
      ∀ y, Fits M d u y → cylinder M a l x y → ∀ U, M.mem U T → M.mem y U := by
  apply hs.induct (P:=fun t => ∃ x, Fits M d u x ∧ ∃ a, Small M a ∧ M.sub a d ∧
    ∃ l : N M, ∀ y, Fits M d u y → cylinder M a l x y → ∀ U, M.mem U t → M.mem y U)
  · board311
  · obtain ⟨x,hx⟩ := hm
    exact ⟨x,hx,_,small_empty M,empty_sub _,0,fun _ _ _ _ he => (M.empty_spec _ he).elim⟩
  rintro t _ ⟨x,hx,a,ha,ad,l,hp⟩ U hu _
  obtain ⟨op,den⟩ := ho _ hu
  obtain ⟨y,hy,cy,hU⟩ := den x hx a ha ad l
  obtain ⟨b,hb,bd,m,hb'⟩ := op y hy hU
  obtain ⟨p,pl,pm⟩ : ∃ p, l ≤ p ∧ m ≤ p := by
    rcases split_lt l m with h|h
    · exact ⟨_,le_of_lt h,refl _⟩
    · exact ⟨_,refl _,h⟩
  refine ⟨y,hy,_,ha.union hb,fun i hi => ((plus_mem _ _ _ _).mp hi).elim (ad i) (bd i),
    p,fun z hz cz V hv => ?_⟩
  rcases (adjoin_iff _ _ _).mp hv with hv|rfl
  · exact hp z hz (fun i hi j hj => (cy i hi j hj).trans
      (cz i ((plus_mem _ _ _ _).mpr (.inl hi)) j (tll hj pl))) V hv
  · exact hb' z hz (fun i hi j hj => cz i ((plus_mem _ _ _ _).mpr (.inr hi)) j (tll hj pm))

theorem blank_array (d : M.obj) : ∃ x, Fits M d M.empty x := by
  obtain ⟨x,hx,he⟩ := map_exists d (V.const M.empty)
  refine ⟨x,⟨hx,fun i hi => ?_⟩,empty_sub _⟩
  rw [he _ hi]
  exact (M.power_spec _ _).mpr (empty_sub _)

/-- The tests are sections on the common tail. No restriction on the
internal finite number of assignments or the number of distinct tests. -/
theorem fill_sections {T : M.obj} (hg : Bank M g) (ht : Vector M n t)
    (hs : Occupied M n t d layout) (hb : Small M b)
    (hT : Small M T)
    (ho : ∀ U, M.mem U T → OpenRel M d M.empty U ∧ DenseRel M d M.empty U) :
    ∃ a f, Small M a ∧ M.sub a d ∧ Filled M n (act M (build M g) n t) a layout b f ∧
      ∀ y, Fits M d f y → ∀ U, M.mem U T → M.mem y U := by
  obtain ⟨x,hx,a,ha,ad,l,hp⟩ := finite_patch hT (blank_array _) ho
  obtain ⟨f,hf,cy⟩ := fill hg ht ha (layout:=layout) (fun i hi => hs _ (ad i hi))
    (restrict_array ad hx.1) l hb
  refine ⟨a,f,ha,ad,hf,fun y hy => hp y ⟨hy.1,empty_sub _⟩ ?_⟩
  intro i hi j hj
  have ef : read M y i = read M f i :=
    read_on hy.1.1 (hy.2 _ ((hf.1.1 _).mpr ⟨i,hi,rfl⟩))
  have h := cy i hi j hj
  rw [fixSlots,(tab_spec _ (f:=read M x) (by obj311)).2 i hi] at h
  rwa [ef]

end IU311Internal
