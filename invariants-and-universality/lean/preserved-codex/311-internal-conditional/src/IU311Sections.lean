import IU311Fresh
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Split (M : Model.{u}) (d a b : M.obj) :=
  (∀ i, M.mem i d ↔ M.mem i a ∨ M.mem i b) ∧ ∀ i, M.mem i a → ¬ M.mem i b

def glue (M : Model.{u}) (d a x y : M.obj) :=
  tab M d fun i => if M.mem i a then read M x i else read M y i

def tailSet (M : Model.{u}) (d a b x U : M.obj) :=
  cut M (Boards M b) fun y => M.mem (glue M d a x y) U
def projSet (M : Model.{u}) (d a b V U : M.obj) :=
  cut M (Boards M a) fun x => ∃ y, ArrayOn M b y ∧ M.mem y V ∧ M.mem (glue M d a x y) U

variable {Γ : Type u} {A : Ctx M Γ} {i j k l m : Γ → M.obj}
theorem vGlue (hi : V A i) (hj : V A j) (hk : V A k) (hl : V A l) :
    V A (fun t => glue M (i t) (j t) (k t) (l t)) := by
  unfold glue
  apply vTab hi
  apply V.ite <;> obj311

theorem vTail (hi : V A i) (hj : V A j) (hk : V A k) (hl : V A l) (hm : V A m) :
    V A (fun t => tailSet M (i t) (j t) (k t) (l t) (m t)) := by
  unfold tailSet
  repeat' first | with_reducible apply vGlue | s311

variable {a b d U x y z : M.obj}

theorem tail_iff (hy : ArrayOn M b y) (d a x U : M.obj) :
    M.mem y (tailSet M d a b x U) ↔ M.mem (glue M d a x y) U := by
  rw [tailSet,mem_cut _ (by repeat' first | with_reducible apply vGlue | s311),
    and_iff_right ((mem_boards _ _).mpr hy)]
theorem proj_iff (hx : ArrayOn M a x) (d b V U : M.obj) :
    M.mem x (projSet M d a b V U) ↔
      ∃ y, ArrayOn M b y ∧ M.mem y V ∧ M.mem (glue M d a x y) U := by
  rw [projSet,mem_cut _ (by repeat' first | with_reducible apply vGlue | s311),
    and_iff_right ((mem_boards _ _).mpr hx)]

theorem Split.left (h : Split M d a b) : M.sub a d :=
  fun _ hi => (h.1 _).mpr (.inl hi)
theorem Split.right (h : Split M d a b) : M.sub b d :=
  fun _ hi => (h.1 _).mpr (.inr hi)
theorem glue_spec (d a x y : M.obj) :
    On M d (glue M d a x y) ∧ ∀ i, M.mem i d → read M (glue M d a x y) i =
    if M.mem i a then read M x i else read M y i :=
  tab_spec _ (by apply V.ite <;> obj311)

theorem Split.fits (h : Split M d a b) (hx : ArrayOn M a x) (hy : ArrayOn M b y) :
    Fits M d M.empty (glue M d a x y) := by
  refine ⟨⟨(glue_spec _ _ _ _).1,fun i hi => ?_⟩,empty_sub _⟩
  rw [(glue_spec _ _ _ _).2 _ hi]
  split
  · exact hx.2 _ (by assumption)
  · exact hy.2 _ (((h.1 _).mp hi).resolve_left (by assumption))

theorem Split.merge (h : Split M d a b) (hz : ArrayOn M d z) :
    glue M d a (fixSlots M a z) (fixSlots M b z) = z := by
  apply On.ext (glue_spec _ _ _ _).1 hz.1
  intro i hi
  rw [(glue_spec _ _ _ _).2 _ hi,fixSlots,fixSlots]
  split
  · exact (tab_spec _ (f:=read M z) (by obj311)).2 _ (by assumption)
  · exact (tab_spec _ (f:=read M z) (by obj311)).2 _
      (((h.1 _).mp hi).resolve_left (by assumption))

theorem cyl_piece {s : M.obj} (hs : Small M s) (a : M.obj) :
    ∃ t, Small M t ∧ M.sub t a ∧ ∀ i, M.mem i s → M.mem i a → M.mem i t := by
  obtain ⟨t,h⟩ := sep s (p:=fun i => M.mem i a) (by obj311)
  exact ⟨t,hs.subset (fun _ hi => ((h _).mp hi).1),fun _ hi => ((h _).mp hi).2,
    fun _ hi ha => (h _).mpr ⟨hi,ha⟩⟩

theorem tail_open (h : Split M d a b) (hx : ArrayOn M a x)
    (ho : OpenRel M d M.empty U) : OpenRel M b M.empty (tailSet M d a b x U) := by
  intro y hy hu
  obtain ⟨s,hs,sd,l,he⟩ := ho _ (h.fits hx hy.1) ((tail_iff hy.1 _ _ _ _).mp hu)
  obtain ⟨t,ht,tb,hsub⟩ := cyl_piece hs b
  refine ⟨t,ht,tb,l,fun z hz c => (tail_iff hz.1 _ _ _ _).mpr (he _ (h.fits hx hz.1) ?_)⟩
  intro i hi j hj
  rw [(glue_spec _ _ _ _).2 _ (sd _ hi),(glue_spec _ _ _ _).2 _ (sd _ hi)]
  split
  · exact Iff.rfl
  · exact c _ (hsub _ hi (((h.1 _).mp (sd _ hi)).resolve_left (by assumption))) j hj

theorem proj_open (h : Split M d a b) (ho : OpenRel M d M.empty U) (V : M.obj) :
    OpenRel M a M.empty (projSet M d a b V U) := by
  intro x hx hu
  obtain ⟨y,hy,hv,e⟩ := (proj_iff hx.1 _ _ _ _).mp hu
  obtain ⟨s,hs,sd,l,he⟩ := ho _ (h.fits hx.1 hy) e
  obtain ⟨t,ht,ta,hsub⟩ := cyl_piece hs a
  refine ⟨t,ht,ta,l,fun z hz c => (proj_iff hz.1 _ _ _ _).mpr
    ⟨_,hy,hv,he _ (h.fits hz.1 hy) ?_⟩⟩
  intro i hi j hj
  rw [(glue_spec _ _ _ _).2 _ (sd _ hi),(glue_spec _ _ _ _).2 _ (sd _ hi)]
  split
  · exact c _ (hsub _ hi (by assumption)) j hj
  · exact Iff.rfl


theorem proj_dense {V : M.obj} (h : Split M d a b) (hu : DenseRel M d M.empty U)
    (hv : Patch M b M.empty V) : DenseRel M a M.empty (projSet M d a b V U) := by
  intro x hx s hs sa l
  obtain ⟨op,y,hy,he⟩ := hv
  obtain ⟨t,ht,tb,k,hc⟩ := op _ hy he
  obtain ⟨m,hl,hk⟩ : ∃ m, l ≤ m ∧ k ≤ m := by
    rcases split_lt l k with e|e
    · exact ⟨_,le_of_lt e,refl _⟩
    · exact ⟨_,refl _,e⟩
  obtain ⟨z,hz,cy,hU⟩ := hu _ (h.fits hx.1 hy.1) _ (hs.union ht)
    (fun i hi => ((plus_mem _ _ _ _).mp hi).elim
      (fun e => h.left _ (sa _ e)) (fun e => h.right _ (tb _ e))) m
  have zl := restrict_array h.left hz.1
  have zr := restrict_array h.right hz.1
  refine ⟨_,⟨zl,empty_sub _⟩,?_,(proj_iff zl _ _ _ _).mpr
    ⟨_,zr,hc _ ⟨zr,empty_sub _⟩ ?_,by rwa [h.merge hz.1]⟩⟩
  · intro i hi j hj
    have e := cy _ ((plus_mem _ _ _ _).mpr (.inl hi)) j (tll hj hl)
    rw [(glue_spec _ _ _ _).2 _ (h.left _ (sa _ hi)),ite_eq_left (sa _ hi)] at e
    rwa [fixSlots,(tab_spec _ (f:=read M z) (by obj311)).2 i (sa _ hi)]
  · intro i hi j hj
    have e := cy _ ((plus_mem _ _ _ _).mpr (.inr hi)) j (tll hj hk)
    rw [(glue_spec _ _ _ _).2 _ (h.right _ (tb _ hi)),ite_eq_right
      (show ¬ M.mem i a from fun ha => h.2 i ha (tb _ hi))] at e
    rwa [fixSlots,(tab_spec _ (f:=read M z) (by obj311)).2 i (tb _ hi)]

theorem often_mem {u : M.obj} (o : OpenRel M d u U) (den : DenseRel M d u U) :
    Residual M d u (fun x => M.mem x U) := by
  obtain ⟨f,hf,he⟩ := map_exists M.omega (V.const U)
  refine ⟨f,⟨hf,fun i => by rw [he _ i.ok]; exact ⟨o,den⟩⟩,fun x _ h => ?_⟩
  rw [← he _ (0 : N M).ok]
  exact h 0

theorem good_sections {B : M.obj} (h : Split M d a b) (ho : OpenRel M d M.empty U)
    (hu : DenseRel M d M.empty U) (hb : BaseOf M b M.empty B)
    (inter : OmegaMeet M a M.empty) :
    Residual M a M.empty (fun x =>
      OpenRel M b M.empty (tailSet M d a b x U) ∧ DenseRel M b M.empty (tailSet M d a b x U)) := by
  let R (i x : M.obj) := Patch M b M.empty (read M B i) → M.mem x (projSet M d a b (read M B i) U)
  have hd : D (base M).up (fun t => R t.1 t.2) := by
    unfold R Patch projSet
    repeat' first | with_reducible apply vGlue | with_reducible apply dOpen | s311
  have each (i : N M) : Residual M a M.empty (R i.v) := by
    by_cases e : Patch M b M.empty (read M B i.v)
    · exact (often_mem (proj_open h ho _) (proj_dense h hu e)).mono fun _ _ hh _ => hh
    exact plain fun _ _ h => (e h).elim
  refine (inter _ hd each).mono fun x hx good => ⟨tail_open h hx.1 ho,?_⟩
  intro y hy s hs sb n
  let V := cut M (Boards M b) fun z => cylinder M s n y z
  have spec (z) (hz : ArrayOn M b z) : M.mem z V ↔ cylinder M s n y z :=
    (mem_cut _ (by board311) _).trans (and_iff_right ((mem_boards _ _).mpr hz))
  have patch : Patch M b M.empty V := by
    refine ⟨fun z hz he => ⟨s,hs,sb,n,fun z' hz' cy => (spec _ hz'.1).mpr ?_⟩,
      y,hy,(spec _ hy.1).mpr (fun _ _ _ _ => Iff.rfl)⟩
    exact fun i hi j hj => ((spec _ hz.1).mp he i hi j hj).trans (cy i hi j hj)
  obtain ⟨i,hi,hit⟩ := hb.2 _ patch
  obtain ⟨z,hz,hv,hg⟩ := (proj_iff hx.1 _ _ _ _).mp (good i hi)
  have fit : Fits M b M.empty z := ⟨hz,empty_sub _⟩
  exact ⟨z,fit,(spec _ hz).mp (hit _ fit hv),(tail_iff hz _ _ _ _).mpr hg⟩

end IU311Internal
