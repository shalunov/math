import IU311Symbols
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {d x a u W p L : M.obj}

theorem mark_restrict (ha : Small M a) (had : M.sub a d) (hp : ArrayOn M d p) :
    Mark M d (fixSlots M a p) := by
  have e (y) : M.mem y (fixSlots M a p) ↔ ∃ i, M.mem i a ∧
      M.ordered i (read M p i) = y := by
    obtain ⟨h,he⟩ := tab_spec a (f:=read M p) (by obj311)
    rw [fixSlots,h]
    exact exists_congr fun i => and_congr_right fun hi => by rw [he i hi]; exact eq_comm
  refine ⟨ha.image (by obj311) e,p,hp,fun y hy => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (e y).mp hy
  exact (hp.1 _).mpr ⟨_,had _ hi,rfl⟩

theorem mark_domain (hx : ArrayOn M d x) (hu : Small M u) (hs : M.sub u x) :
    ∃ a, Small M a ∧ M.sub a d ∧ fixSlots M a x = u := by
  let fst := fun z => pick M.empty fun j => z = M.ordered j (read M x j)
  have ef (i) : fst (M.ordered i (read M x i)) = i :=
    pick_spec rfl fun j e => (op_inj e).1.symm
  have hv : V (base M) fst := by unfold fst; apply V.pick <;> obj311
  obtain ⟨a,ha⟩ := IU823FO.replace u hv
  have ea (i) : M.mem i a ↔ M.mem (M.ordered i (read M x i)) u := by
    rw [ha]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨j,_,rfl⟩ := (hx.1 z).mp (hs z hz)
      rwa [ef]
    · exact fun h => ⟨_,h,(ef _).symm⟩
  have ad : M.sub a d := by
    intro i hi
    obtain ⟨j,hj,e⟩ := (hx.1 _).mp (hs _ ((ea i).mp hi))
    exact (op_inj e).1.symm ▸ hj
  refine ⟨a,hu.image hv (fun y => (ha y).trans
    (exists_congr fun _ => and_congr_right fun _ => eq_comm)),ad,?_⟩
  obtain ⟨h,he⟩ := tab_spec a (f:=read M x) (by obj311)
  apply M.ext
  intro z
  rw [fixSlots,h]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [he i hi]
    exact (ea i).mp hi
  · intro hz
    obtain ⟨i,_,rfl⟩ := (hx.1 _).mp (hs z hz)
    have hi := (ea i).mpr hz
    exact ⟨_,hi,by rw [he i hi]⟩

/-- Conditions only on elementary marked sections. -/
structure Slicing (M : Model.{u}) (d : M.obj) : Prop where
  base : OmegaMeet M d M.empty
  back : ∀ a, Small M a → M.sub a d → FromSlices M d a
  regular : ∀ u, Mark M d u → CategoryRules M d u
  select : ∀ u, Mark M d u → LocalSelection M d u

def Retain (M : Model.{u}) (d L a x : M.obj) :=
  ∀ w, M.mem w (Labels M d (fixSlots M a x) L) → M.mem w (read M L x)

theorem retain (h : Slicing M d) (hl : BoardList M d L) (ha : Small M a) (had : M.sub a d) :
    Residual M d M.empty (Retain M d L a) := by
  apply h.back _ ha had _ (by unfold Retain; cross311)
  intro p hp
  have hm := mark_restrict ha had hp
  have hr := h.regular _ hm
  obtain ⟨t,_,ht⟩ := labels_countable hr hm hl (h.select _ hm)
  let U := Labels M d (fixSlots M a p) L
  let R (i x : M.obj) := M.mem (read M t i) U → M.mem (read M t i) (read M L x)
  have per (i : N M) : Residual M d (fixSlots M a p) (R i.v) := by
    by_cases hu : M.mem (read M t i.v) U
    · have hw := ((mem_labels _ _ _ _).mp hu).2
      exact Residual.mono hw fun _ _ h _ => h
    · exact plain fun _ _ hg => (hu hg).elim
  have all := hr.omegaMeet R (by unfold R; obj311) per
  refine all.mono fun x hx hs w hw => ?_
  rw [restrict_eq had hp hx] at hw
  obtain ⟨i,hi⟩ := ((ht _).mp hw).2
  have a := hs i
  unfold R at a
  rw [hi] at a
  exact a hw

def Windows (M : Model.{u}) (d W : M.obj) :=
  On M M.omega W ∧ (∀ i : N M, Small M (read M W i.v) ∧ M.sub (read M W i.v) d) ∧
  ∀ a, Small M a → M.sub a d → ∃ i : N M, read M W i.v = a

def FromLabel (M : Model.{u}) (d L x : M.obj) :=
  ∀ w, (∃ u, Small M u ∧ M.sub u x ∧ M.mem w (Labels M d u L)) → M.mem w (read M L x)

theorem labels_suffice (h : Slicing M d) (hl : BoardList M d L) (hw : Windows M d W) :
    Residual M d M.empty (FromLabel M d L) := by
  have r := h.base (fun i => Retain M d L (read M W i)) (by unfold Retain; cross311)
    (fun i => retain h hl (hw.2.1 i).1 (hw.2.1 i).2)
  refine r.mono fun x hx hs w hm => ?_
  obtain ⟨u,hu,sub,hv⟩ := hm
  obtain ⟨a,ha,had,rfl⟩ := mark_domain hx.1 hu sub
  obtain ⟨i,rfl⟩ := hw.2.2 _ ha had
  exact hs i w hv

def RowDirection (M : Model.{u}) (d L : M.obj) :=
  Residual M d M.empty (fun x => ∀ w, M.mem w (read M L x) →
    ∃ u, Small M u ∧ M.sub u x ∧ M.mem w (Labels M d u L))

theorem intrinsic_witness (h : Slicing M d) (hl : BoardList M d L) (hw : Windows M d W)
    (row : RowDirection M d L) :
    Residual M d M.empty (fun x => ¬ M.mem x (Misses M d L)) := by
  apply (Residual.and row (labels_suffice h hl hw)).mono
  intro x _ hh hm
  rw [Misses,mem_cut _ (by cross311)] at hm
  exact hm.2 fun w => ⟨hh.1 w,hh.2 w⟩

theorem unite_witness {I F : M.obj} (hi : M.Ordinal I) (un : Unite M d I)
    (h : Slicing M d) (hw : Windows M d W)
    (hf : ∀ i, M.mem i I → BoardList M d (read M F i))
    (row : ∀ i, M.mem i I → RowDirection M d (read M F i)) :
    Residual M d M.empty (fun x => ∀ i, M.mem i I → ¬ M.mem x (Misses M d (read M F i))) :=
  unite_intrinsic hi un _ (by unfold Misses; cross311)
    fun i he => intrinsic_witness h (hf _ he) hw (row _ he)

end IU311Internal
